import Conformal49.LongSurfaceCK
import Conformal49.LongShear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The analytic equation used in Long's surface extension, with its
actual initial jet and the three metric identities on the solution cylinder. -/
namespace Conformal49.LongSurfaceEvolution
noncomputable section
open Set Filter Schlafli.DirectionalJetWords LongSurfaceCK LongGram
open scoped ContDiff Topology RealInnerProductSpace

structure Metric where
  xx : D → ℝ
  xt : D → ℝ
  tt : D → ℝ

def Metric.gamma (g : Metric) : D → ℝ := LongShear.gamma g.xx g.xt g.xt 1 1
def Metric.curvature (g : Metric) (z : D) :=
  dir dt g.gamma z - dir dx (dir dx g.tt) z / 2

def Metric.analytic (g : Metric) (z : D) : Prop :=
  AnalyticAt ℝ g.xx z ∧ AnalyticAt ℝ g.xt z ∧ AnalyticAt ℝ g.tt z

theorem Metric.gammaA (g : Metric) {z : D} (h : g.analytic z) : AnalyticAt ℝ g.gamma z :=
  (((dirA h.2.1 dx).add (dirA h.2.1 dx)).sub (dirA h.1 dt)).div analyticAt_const (by norm_num)

def frame {n : ℕ} (q : Jet (Vec n)) : Frame n 3 :=
  fun i => ![q.1.2.1 i,q.1.2.2 i,q.2.1 i]

def values {n : ℕ} (g : Metric) (q : Jet (Vec n)) : Vec 3 :=
  ![dir dt g.xt q.1.1 - dir dx g.tt q.1.1 / 2, dir dt g.tt q.1.1 / 2,
    q.2.2 ⬝ᵥ q.2.2 + g.curvature q.1.1]

def rhs {n : ℕ} (g : Metric) (w : Vec n) (q : Jet (Vec n)) : Vec n :=
  project (frame q) w (values g q)

theorem frameA {n : ℕ} (q : Jet (Vec n)) (i : Fin n) (j : Fin 3) :
    AnalyticAt ℝ (fun y => frame y i j) q := by
  have A : ContDiffAt ℝ ω (id : Jet (Vec n) → Jet (Vec n)) q := contDiffAt_id
  fin_cases j
  · exact analyticAt_pi_iff.mp A.fst.snd.fst.analyticAt i
  · exact analyticAt_pi_iff.mp A.fst.snd.snd.analyticAt i
  · exact analyticAt_pi_iff.mp A.snd.fst.analyticAt i

theorem regular_near {n : ℕ} (q : Jet (Vec n)) (hd : (gram (frame q)).det ≠ 0) :
    ∀ᶠ j in 𝓝 q, (gram (frame j)).det ≠ 0 := by
  have a (i k : Fin 3) : AnalyticAt ℝ (fun y => gram (frame y) i k) q :=
    Finset.analyticAt_sum Finset.univ fun k' _ => (frameA q k' i).mul (frameA q k' k)
  have detA : AnalyticAt ℝ (fun y => (gram (frame y)).det) q := by
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_sum _ fun s _ => analyticAt_const.mul
      (Finset.analyticAt_prod _ fun i _ => a (s i) i)
  exact detA.continuousAt.eventually_ne hd

theorem rhs_analytic {n : ℕ} (g : Metric) (w : Vec n) (q : Jet (Vec n))
    (ha : g.analytic q.1.1) (hd : (gram (frame q)).det ≠ 0) : AnalyticAt ℝ (rhs g w) q := by
  have A : ContDiffAt ℝ ω (id : Jet (Vec n) → Jet (Vec n)) q := contDiffAt_id
  have p : AnalyticAt ℝ (fun y : Jet (Vec n) => y.1.1) q := A.fst.fst.analyticAt
  have du : AnalyticAt ℝ (fun y : Jet (Vec n) => y.2.2 ⬝ᵥ y.2.2) q := by
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_pi_iff.mp A.snd.snd.analyticAt i).mul (analyticAt_pi_iff.mp A.snd.snd.analyticAt i)
  have ca := (dirA (g.gammaA ha) dt).sub ((dirA (dirA ha.2.2 dx) dx).div analyticAt_const
    (by norm_num : (2:ℝ) ≠ 0))
  apply project_analytic frame (fun _ => w) (values g) (frameA q) analyticAt_const _ hd
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact ((dirA ha.2.1 dt).sub ((dirA ha.2.2 dx).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0))).comp (x:=q) (f:=fun y : Jet (Vec n) => y.1.1) p
  · exact ((dirA ha.2.2 dt).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)).comp (x:=q) (f:=fun y : Jet (Vec n) => y.1.1) p
  · exact du.add (ca.comp (x:=q) (f:=fun y : Jet (Vec n) => y.1.1) p)

variable {n : ℕ}

/-- The Gram solve gives all three of Long's evolution pairings, on any
jet where the tangent, velocity and tangential acceleration are independent. -/
theorem pairings (g : Metric) (w : Vec n) (q : Jet (Vec n))
    (hd : (gram (frame q)).det ≠ 0) :
    q.1.2.1 ⬝ᵥ rhs g w q = dir dt g.xt q.1.1 - dir dx g.tt q.1.1 / 2 ∧
    q.1.2.2 ⬝ᵥ rhs g w q = dir dt g.tt q.1.1 / 2 ∧
    q.2.1 ⬝ᵥ rhs g w q = q.2.2 ⬝ᵥ q.2.2 + g.curvature q.1.1 := by
  have h := satisfies (frame q) w (values g q) hd
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

theorem jetA {G : D → Vec n} {z : D} (h : AnalyticAt ℝ G z) : AnalyticAt ℝ (jet G) z :=
  (analyticAt_id.prod ((dirA h dx).prod (dirA h dt))).prod
    ((dirA (dirA h dx) dx).prod (dirA (dirA h dt) dx))

theorem trace_jet {S T : Set ℝ} (hs : IsOpen S) (t₀ : 0 ∈ T)
    {G : D → Vec n} {f v : ℝ → Vec n} (ga : AnalyticOnNhd ℝ G (S ×ˢ T))
    (f₀ : ∀ x ∈ S, G (x,0) = f x) (v₀ : ∀ x ∈ S, dir dt G (x,0) = v x)
    {x : ℝ} (hx : x ∈ S) : jet G (x,0) = (((x,0),deriv f x,v x),
      deriv (deriv f) x,deriv v x) := by
  have a := ga (x,0) ⟨hx,t₀⟩
  have tang (y) (hy : y ∈ S) := trace_dx hs f₀ hy (ga (y,0) ⟨hy,t₀⟩).differentiableAt
  exact Prod.ext (Prod.ext rfl (Prod.ext (tang x hx) (v₀ x hx)))
    (Prod.ext (trace_dx hs tang hx (dirA a dx).differentiableAt)
      (trace_dx hs v₀ hx (dirA a dt).differentiableAt))

def isometry (g : Metric) (G : D → Vec n) (z : D) : Prop :=
  dir dx G z ⬝ᵥ dir dx G z = g.xx z ∧ dir dx G z ⬝ᵥ dir dt G z = g.xt z ∧
  dir dt G z ⬝ᵥ dir dt G z = g.tt z

def initial (g : Metric) (f v : ℝ → Vec n) (x : ℝ) : Prop :=
  deriv f x ⬝ᵥ deriv f x = g.xx (x,0) ∧ deriv f x ⬝ᵥ v x = g.xt (x,0) ∧
  v x ⬝ᵥ v x = g.tt (x,0) ∧ deriv (deriv f) x ⬝ᵥ v x = g.gamma (x,0)

private abbrev euclid (n : ℕ) := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap

theorem inner_dot (v w : Vec n) :
    ⟪euclid n v,euclid n w⟫ = v ⬝ᵥ w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact dotProduct_comm w v

/-- On a whole open cylinder, the analytic solution of the projected
equation with the slice pairings induces exactly the prescribed metric. -/
theorem metric_on_cylinder (g : Metric) (w : Vec n) (f v : ℝ → Vec n) (G : D → Vec n)
    {S T : Set ℝ} (hs : IsOpen S) (ht : IsOpen T) (t₀ : 0 ∈ T) (hc : IsPreconnected T)
    (ga : AnalyticOnNhd ℝ G (S ×ˢ T)) (hg : ∀ z ∈ S ×ˢ T, g.analytic z)
    (f₀ : ∀ x ∈ S, G (x,0) = f x) (v₀ : ∀ x ∈ S, dir dt G (x,0) = v x)
    (ini : ∀ x ∈ S, initial g f v x)
    (reg : ∀ z ∈ S ×ˢ T, (gram (frame (jet G z))).det ≠ 0)
    (evolve : ∀ z ∈ S ×ˢ T, dir dt (dir dt G) z = rhs g w (jet G z)) :
    ∀ z ∈ S ×ˢ T, isometry g G z := by
  let Ω := S ×ˢ T
  let e := euclid n
  let H := fun z => e (G z)
  let entries : AnalyticMetricConstraints.Cylinder.Entries ℝ Unit := ⟨g.tt,fun _ => g.xt,fun _ _ => g.xx⟩
  let axes : Unit → ℝ := fun _ => 1
  have ho : IsOpen Ω := hs.prod ht
  have smoothH : ContDiffOn ℝ ∞ H Ω := fun z hz =>
    ((e.analyticAt _).comp (ga z hz)).contDiffAt.contDiffWithinAt
  have one (a : D) (z) (hz : z ∈ Ω) : dir a H z = e (dir a G z) :=
    linear_dir e (ga z hz).differentiableAt a
  have two (a b : D) (z) (hz : z ∈ Ω) : dir a (dir b H) z = e (dir a (dir b G) z) :=
    (dir_congr ho (one b) a hz).trans (linear_dir e (dirA (ga z hz) b).differentiableAt a)
  have onSlice (x) (hx : x ∈ S) := trace_jet hs t₀ ga f₀ v₀ hx
  have ev (z) (hz : z ∈ Ω) := pairings g w (jet G z) (reg z hz)
  have lines (x) (hx : x ∈ S) := ini x hx
  have all := AnalyticMetricConstraints.Cylinder.induced_metric axes hs ht hc t₀ H entries smoothH
    (fun z hz => (hg z hz).2.2.contDiffAt.contDiffWithinAt)
    (fun _ z hz => (hg z hz).2.1.contDiffAt.contDiffWithinAt)
    (fun _ _ z hz => (hg z hz).1.contDiffAt.contDiffWithinAt)
    (by
      intro x hx
      change ⟪dir dt H (x,0),dir dt H (x,0)⟫ - g.tt (x,0) = 0
      rw [one dt _ ⟨hx,t₀⟩,inner_dot,v₀ x hx,(lines x hx).2.2.1,sub_self])
    (by
      intro _ x hx
      change ⟪dir dt H (x,0),dir dx H (x,0)⟫ - g.xt (x,0) = 0
      have s := onSlice x hx
      rw [one dt _ ⟨hx,t₀⟩,one dx _ ⟨hx,t₀⟩,inner_dot,v₀ x hx,
        show dir dx G (x,0) = deriv f x from congrArg (fun q : Jet (Vec n) => q.1.2.1) s,
        dotProduct_comm,(lines x hx).2.1,sub_self])
    (by
      intro _ _ x hx
      change ⟪dir dx H (x,0),dir dx H (x,0)⟫ - g.xx (x,0) = 0
      rw [one dx _ ⟨hx,t₀⟩,inner_dot,
        show dir dx G (x,0) = deriv f x from congrArg (fun q : Jet (Vec n) => q.1.2.1) (onSlice x hx),
        (lines x hx).1,sub_self])
    (by
      intro _ _ x hx
      change ⟪dir dx (dir dx H) (x,0),dir dt H (x,0)⟫ - g.gamma (x,0) = 0
      rw [two dx dx _ ⟨hx,t₀⟩,one dt _ ⟨hx,t₀⟩,inner_dot,v₀ x hx,
        show dir dx (dir dx G) (x,0) = deriv (deriv f) x from congrArg (fun q : Jet (Vec n) => q.2.1) (onSlice x hx),
        (lines x hx).2.2.2,sub_self])
    (by
      intro z hz
      change ⟪dir dt (dir dt H) z,dir dt H z⟫ = _
      rw [two dt dt z hz,one dt z hz,inner_dot,evolve z hz,dotProduct_comm]
      exact (ev z hz).2.1)
    (by
      intro _ z hz
      change ⟪dir dt (dir dt H) z,dir dx H z⟫ = _
      rw [two dt dt z hz,one dx z hz,inner_dot,evolve z hz,dotProduct_comm]
      exact (ev z hz).1)
    (by
      intro _ _ z hz
      change ⟪dir dt (dir dt H) z,dir dx (dir dx H) z⟫ =
        ⟪dir dx (dir dt H) z,dir dx (dir dt H) z⟫ + dir dt g.gamma z - dir dx (dir dx g.tt) z / 2
      rw [two dt dt z hz,two dx dx z hz,two dx dt z hz,inner_dot,inner_dot,evolve z hz,dotProduct_comm (rhs _ _ _)]
      exact (ev z hz).2.2.trans (by simp only [Metric.curvature,jet]; ring))
  intro z hz
  obtain ⟨tt,xt,xx⟩ := all z hz
  change ⟪dir dt H z,dir dt H z⟫ = g.tt z at tt
  have c : ⟪dir dt H z,dir dx H z⟫ = g.xt z := xt ()
  have a : ⟪dir dx H z,dir dx H z⟫ = g.xx z := xx () ()
  rw [one dt z hz,inner_dot] at tt
  rw [one dt z hz,one dx z hz,inner_dot,dotProduct_comm] at c
  rw [one dx z hz,inner_dot] at a
  exact ⟨a,c,tt⟩

/-- Apply normal-form CK once and shrink to the same cylinder for regularity,
initial pairings and the metric. All derivatives below are those of the map. -/
theorem solve (ck : NormalCK (Vec n)) (g : Metric) (w : Vec n) (f v : ℝ → Vec n)
    (ha : g.analytic 0) (hf : AnalyticAt ℝ f 0) (hv : AnalyticAt ℝ v 0)
    (hd : (gram (frame (initialJet f v))).det ≠ 0) (ini : ∀ᶠ x in 𝓝 0, initial g f v x) :
    ∃ (S T : Set ℝ) (G : D → Vec n), IsOpen S ∧ 0 ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧
      AnalyticOnNhd ℝ G (S ×ˢ T) ∧ (∀ x ∈ S, G (x,0) = f x) ∧
      (∀ x ∈ S, dir dt G (x,0) = v x) ∧
      (∀ z ∈ S ×ˢ T, isometry g G z) ∧ dir dt (dir dt G) 0 = rhs g w (initialJet f v) := by
  obtain ⟨S,T,G,hs,s₀,ht,t₀,c,ga,f₀,v₀,pde⟩ :=
    ck (rhs g w) f v hf hv (rhs_analytic g w _ ha hd)
  have center : (0 : D) ∈ S ×ˢ T := ⟨s₀,t₀⟩
  have base : jet G 0 = initialJet f v := trace_jet hs t₀ ga f₀ v₀ s₀
  have nearReg := (jetA (ga 0 center)).continuousAt.tendsto.eventually
    (base.symm ▸ regular_near (initialJet f v) hd)
  have line : ∀ᶠ z : D in 𝓝 0, initial g f v z.1 :=
    continuous_fst.continuousAt.tendsto.eventually ini
  have nh : ∀ᶠ z : D in 𝓝 0, z ∈ S ×ˢ T ∧ g.analytic z ∧
      (gram (frame (jet G z))).det ≠ 0 ∧ initial g f v z.1 := by
    filter_upwards [(hs.prod ht).mem_nhds center,ha.1.eventually_analyticAt,
      ha.2.1.eventually_analyticAt,ha.2.2.eventually_analyticAt,nearReg,line] with z a b c d e f
    exact ⟨a,⟨b,c,d⟩,e,f⟩
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp nh
  let I := Metric.ball (0:ℝ) r
  have i₀ : 0 ∈ I := Metric.mem_ball_self hr
  have hI (z : D) (h : z ∈ I ×ˢ I) := ball (show dist z 0 < r from max_lt h.1 h.2)
  have pos (x) (hx : x ∈ I) := f₀ x (hI (x,0) ⟨hx,i₀⟩).1.1
  have vel (x) (hx : x ∈ I) := v₀ x (hI (x,0) ⟨hx,i₀⟩).1.1
  refine ⟨I,I,G,Metric.isOpen_ball,i₀,Metric.isOpen_ball,i₀,fun z hz => ga z (hI z hz).1,
    pos,vel,?_,(pde 0 center).trans (congrArg (rhs g w) base)⟩
  exact metric_on_cylinder g w f v G Metric.isOpen_ball Metric.isOpen_ball i₀
    (convex_ball (0:ℝ) r).isPreconnected (fun z hz => ga z (hI z hz).1)
    (fun z hz => (hI z hz).2.1) pos vel (fun x hx => (hI (x,0) ⟨hx,i₀⟩).2.2.2)
    (fun z hz => (hI z hz).2.2.1) (fun z hz => pde z (hI z hz).1)

end
end Conformal49.LongSurfaceEvolution
