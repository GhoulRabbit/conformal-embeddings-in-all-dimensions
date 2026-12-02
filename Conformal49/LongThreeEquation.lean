import Conformal49.LongThreeCK

/-! The six Cauchy equations for the transverse acceleration of a
three-dimensional isometric immersion. The projected acceleration is
jointly analytic at every regular jet. -/
namespace Conformal49.LongThreeEquation
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeCK
open Schlafli.DirectionalJetWords (dir swap)
open LongSurfaceCK (D dirA)
open scoped ContDiff Topology

variable {n : ℕ}

def analytic (g : Ambient) (p : Z) : Prop :=
  (∀ i j, AnalyticAt ℝ (g.tangent i j) p) ∧ (∀ i, AnalyticAt ℝ (g.mixed i) p) ∧
    AnalyticAt ℝ g.transverse p

theorem analytic_normalized {g : Ambient} (h : Normalized g) : analytic g 0 :=
  ⟨h.tangentA,h.mixedA,h.transverseA⟩

theorem analytic_near {g : Ambient} {p : Z} (h : analytic g p) :
    ∀ᶠ z in 𝓝 p, analytic g z := by
  have a := (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
    (h.1 i j).eventually_analyticAt)
  have b := Filter.eventually_all.mpr fun i => (h.2.1 i).eventually_analyticAt
  filter_upwards [a,b,h.2.2.eventually_analyticAt] with z ha hb hc using ⟨ha,hb,hc⟩

def curvature (g : Ambient) (i j : I) (z : Z) :=
  dir t (g.gamma i j) z - dir (sp i) (dir (sp j) g.transverse) z / 2

def frame (q : Jet (Vec n)) : Frame n 6 := fun k =>
  ![q.1.2.1 0 k,q.1.2.1 1 k,q.1.2.2 k,q.2.1 0 0 k,q.2.1 0 1 k,q.2.1 1 1 k]

def mixValue (g : Ambient) (i : I) (z : Z) := dir t (g.mixed i) z - dir (sp i) g.transverse z / 2
def secondValue (g : Ambient) (i j : I) (q : Jet (Vec n)) :=
  q.2.2 i ⬝ᵥ q.2.2 j + curvature g i j q.1.1

def values (g : Ambient) (q : Jet (Vec n)) : Vec 6 :=
  ![mixValue g 0 q.1.1,mixValue g 1 q.1.1,dir t g.transverse q.1.1 / 2,
    secondValue g 0 0 q,secondValue g 0 1 q,secondValue g 1 1 q]

def rhs (g : Ambient) (w : Vec n) (q : Jet (Vec n)) : Vec n :=
  project (frame q) w (values g q)

theorem jetA {G : Z → Vec n} {z : Z} (h : AnalyticAt ℝ G z) : AnalyticAt ℝ (jet G) z :=
  (analyticAt_id.prod ((analyticAt_pi_iff.mpr fun i => dirA h (sp i)).prod (dirA h t))).prod
    ((analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => dirA (dirA h (sp j)) (sp i)).prod
      (analyticAt_pi_iff.mpr fun i => dirA (dirA h t) (sp i)))

theorem frameA (q : Jet (Vec n)) (k : Fin n) (j : Fin 6) :
    AnalyticAt ℝ (fun y => frame y k j) q := by
  have A : ContDiffAt ℝ ω (id : Jet (Vec n) → Jet (Vec n)) q := contDiffAt_id
  have first (i : I) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp A.fst.snd.fst.analyticAt i) k
  have second (i j : I) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp A.snd.fst.analyticAt i) j) k
  fin_cases j
  · exact first 0
  · exact first 1
  · exact analyticAt_pi_iff.mp A.fst.snd.snd.analyticAt k
  · exact second 0 0
  · exact second 0 1
  · exact second 1 1

theorem regular_near (q : Jet (Vec n)) (hd : (gram (frame q)).det ≠ 0) :
    ∀ᶠ j in 𝓝 q, (gram (frame j)).det ≠ 0 := by
  have a (i j : Fin 6) : AnalyticAt ℝ (fun y => gram (frame y) i j) q :=
    Finset.analyticAt_sum Finset.univ fun k _ => (frameA q k i).mul (frameA q k j)
  have detA : AnalyticAt ℝ (fun y => (gram (frame y)).det) q := by
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_prod _ fun i _ => a (s i) i)
  exact detA.continuousAt.eventually_ne hd

theorem gamma_analytic (g : Ambient) {z : Z} (ha : analytic g z) (i j : I) :
    AnalyticAt ℝ (g.gamma i j) z :=
  (((dirA (ha.2.1 j) (sp i)).add (dirA (ha.2.1 i) (sp j))).sub (dirA (ha.1 i j) t)).div
    analyticAt_const (by norm_num)

theorem rhs_analytic (g : Ambient) (w : Vec n) (q : Jet (Vec n))
    (ha : analytic g q.1.1) (hd : (gram (frame q)).det ≠ 0) : AnalyticAt ℝ (rhs g w) q := by
  have A : ContDiffAt ℝ ω (id : Jet (Vec n) → Jet (Vec n)) q := contDiffAt_id
  let p := fun q : Jet (Vec n) => q.1.1
  have pA : AnalyticAt ℝ p q := A.fst.fst.analyticAt
  have two : (2:ℝ) ≠ 0 := by norm_num
  have mix (i : I) : AnalyticAt ℝ (mixValue g i ∘ p) q :=
    (((dirA (ha.2.1 i) t).sub ((dirA ha.2.2 (sp i)).div analyticAt_const two))).comp (x:=q) (f:=p) pA
  have second (i j : I) : AnalyticAt ℝ (secondValue g i j) q := by
    have u (i : I) (k : Fin n) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp A.snd.snd.analyticAt i) k
    have dot : AnalyticAt ℝ (fun y : Jet (Vec n) => y.2.2 i ⬝ᵥ y.2.2 j) q :=
      Finset.analyticAt_sum Finset.univ fun k _ => (u i k).mul (u j k)
    have c : AnalyticAt ℝ (curvature g i j) (p q) :=
      (dirA (gamma_analytic g ha i j) t).sub ((dirA (dirA ha.2.2 (sp j)) (sp i)).div analyticAt_const two)
    exact dot.add (c.comp pA)
  apply project_analytic frame (fun _ => w) (values g) (frameA q) analyticAt_const _ hd
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact mix 0
  · exact mix 1
  · exact ((dirA ha.2.2 t).div analyticAt_const two).comp (f:=p) pA
  · exact second 0 0
  · exact second 0 1
  · exact second 1 1

theorem pairings (g : Ambient) (w : Vec n) (q : Jet (Vec n)) (hd : (gram (frame q)).det ≠ 0) :
    (∀ i, q.1.2.1 i ⬝ᵥ rhs g w q = mixValue g i q.1.1) ∧
    q.1.2.2 ⬝ᵥ rhs g w q = dir t g.transverse q.1.1 / 2 ∧
    ∀ j : Fin 3, q.2.1 (pair j).1 (pair j).2 ⬝ᵥ rhs g w q =
      secondValue g (pair j).1 (pair j).2 q := by
  have h := satisfies (frame q) w (values g q) hd
  refine ⟨?_,congrFun h 2,?_⟩
  · intro i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  · intro j
    fin_cases j
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5

theorem gamma_sym (g : Ambient) (sym : ∀ i j, g.tangent i j = g.tangent j i) (i j : I) :
    g.gamma i j = g.gamma j i := by
  funext z
  simp only [Ambient.gamma,LongShear.gamma,sym i j,add_comm]

theorem second_pairing (g : Ambient) (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (w : Vec n) {G : Z → Vec n} {z : Z} (ga : AnalyticAt ℝ G z) (hg : analytic g z)
    (hd : (gram (frame (jet G z))).det ≠ 0) (i j : I) :
    dir (sp i) (dir (sp j) G) z ⬝ᵥ rhs g w (jet G z) = secondValue g i j (jet G z) := by
  have eq := (pairings g w (jet G z) hd).2.2
  have reverse : secondValue g 1 0 (jet G z) = secondValue g 0 1 (jet G z) := by
    simp only [secondValue,curvature,jet]
    rw [dotProduct_comm (dir (sp 1) (dir t G) z),gamma_sym g sym 1 0,swap hg.2.2.contDiffAt (sp 1) (sp 0)]
  fin_cases i <;> fin_cases j
  · exact eq 0
  · exact eq 1
  · change dir (sp 1) (dir (sp 0) G) z ⬝ᵥ rhs g w (jet G z) = secondValue g 1 0 (jet G z)
    rw [swap ga.contDiffAt (sp 1) (sp 0),reverse]
    exact eq 1
  · exact eq 2

end
end Conformal49.LongThreeEquation
