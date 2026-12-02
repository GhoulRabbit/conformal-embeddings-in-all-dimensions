import Conformal49.LongThreeEquation

/-! Recover the metric on the three-dimensional open solution cylinder
from the projected acceleration and the data on its central surface. -/
namespace Conformal49.LongThreeEvolution
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeCK LongThreeEquation
open Schlafli.DirectionalJetWords (dir dir_congr)
open LongSurfaceCK (D linear_dir dirA)
open scoped ContDiff Topology RealInnerProductSpace

variable {n : ℕ}

def IsometryAt (g : Ambient) (G : Z → Vec n) (z : Z) : Prop :=
  dir t G z ⬝ᵥ dir t G z = g.transverse z ∧
  (∀ i, dir (sp i) G z ⬝ᵥ dir t G z = g.mixed i z) ∧
  ∀ i j, dir (sp i) G z ⬝ᵥ dir (sp j) G z = g.tangent i j z

def Initial (g : Ambient) (f v : D → Vec n) (x : D) : Prop :=
  v x ⬝ᵥ v x = g.transverse (x,0) ∧
  (∀ i, dir (axis i) f x ⬝ᵥ v x = g.mixed i (x,0)) ∧
  (∀ i j, dir (axis i) f x ⬝ᵥ dir (axis j) f x = g.tangent i j (x,0)) ∧
  ∀ i j, dir (axis i) (dir (axis j) f) x ⬝ᵥ v x = g.gamma i j (x,0)

theorem metric_on_cylinder (g : Ambient) (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (w : Vec n) (f v : D → Vec n) (G : Z → Vec n)
    {S : Set D} {T : Set ℝ} (hs : IsOpen S) (ht : IsOpen T) (t₀ : 0 ∈ T) (hc : IsPreconnected T)
    (ga : AnalyticOnNhd ℝ G (S ×ˢ T)) (hg : ∀ z ∈ S ×ˢ T, analytic g z)
    (tr : ∀ x ∈ S, G (x,0) = f x) (vel : ∀ x ∈ S, dir t G (x,0) = v x)
    (ini : ∀ x ∈ S, Initial g f v x)
    (reg : ∀ z ∈ S ×ˢ T, (gram (frame (jet G z))).det ≠ 0)
    (evol : ∀ z ∈ S ×ˢ T, dir t (dir t G) z = rhs g w (jet G z)) :
    ∀ z ∈ S ×ˢ T, IsometryAt g G z := by
  let Ω := S ×ˢ T
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let H := fun z => e (G z)
  let entries : AnalyticMetricConstraints.Cylinder.Entries D I := ⟨g.transverse,g.mixed,g.tangent⟩
  have ho : IsOpen Ω := hs.prod ht
  have smoothH : ContDiffOn ℝ ∞ H Ω := fun z hz =>
    ((e.analyticAt _).comp (ga z hz)).contDiffAt.contDiffWithinAt
  have one (a : Z) (z) (hz : z ∈ Ω) : dir a H z = e (dir a G z) :=
    linear_dir e (ga z hz).differentiableAt a
  have two (a b : Z) (z) (hz : z ∈ Ω) : dir a (dir b H) z = e (dir a (dir b G) z) :=
    (dir_congr ho (one b) a hz).trans (linear_dir e (dirA (ga z hz) b).differentiableAt a)
  have dot (u v : Vec n) : ⟪e u,e v⟫ = u ⬝ᵥ v := LongSurfaceEvolution.inner_dot u v
  have onSlice (x) (hx : x ∈ S) := trace_jet hs t₀ ga tr vel hx
  have d (i) (x) (hx : x ∈ S) : dir (sp i) G (x,0) = dir (axis i) f x :=
    congrArg (fun q : Jet (Vec n) => q.1.2.1 i) (onSlice x hx)
  have dd (i j) (x) (hx : x ∈ S) : dir (sp i) (dir (sp j) G) (x,0) = dir (axis i) (dir (axis j) f) x :=
    congrArg (fun q : Jet (Vec n) => q.2.1 i j) (onSlice x hx)
  have ev (z) (hz : z ∈ Ω) := pairings g w (jet G z) (reg z hz)
  have all := AnalyticMetricConstraints.Cylinder.induced_metric axis hs ht hc t₀ H entries smoothH
    (fun z hz => (hg z hz).2.2.contDiffAt.contDiffWithinAt)
    (fun i z hz => ((hg z hz).2.1 i).contDiffAt.contDiffWithinAt)
    (fun i j z hz => ((hg z hz).1 i j).contDiffAt.contDiffWithinAt)
    (by
      intro x hx
      change ⟪dir t H (x,0),dir t H (x,0)⟫ - g.transverse (x,0) = 0
      rw [one t _ ⟨hx,t₀⟩,dot,vel x hx,(ini x hx).1,sub_self])
    (by
      intro i x hx
      change ⟪dir t H (x,0),dir (sp i) H (x,0)⟫ - g.mixed i (x,0) = 0
      rw [one t _ ⟨hx,t₀⟩,one (sp i) _ ⟨hx,t₀⟩,dot,vel x hx,d i x hx,
        dotProduct_comm,(ini x hx).2.1 i,sub_self])
    (by
      intro i j x hx
      change ⟪dir (sp i) H (x,0),dir (sp j) H (x,0)⟫ - g.tangent i j (x,0) = 0
      rw [one (sp i) (x,0) ⟨hx,t₀⟩,one (sp j) (x,0) ⟨hx,t₀⟩,dot,d i x hx,d j x hx,
        (ini x hx).2.2.1 i j,sub_self])
    (by
      intro i j x hx
      change ⟪dir (sp i) (dir (sp j) H) (x,0),dir t H (x,0)⟫ - g.gamma i j (x,0) = 0
      rw [two _ _ _ ⟨hx,t₀⟩,one t _ ⟨hx,t₀⟩,dot,vel x hx,dd i j x hx,(ini x hx).2.2.2 i j,sub_self])
    (by
      intro z hz
      change ⟪dir t (dir t H) z,dir t H z⟫ = _
      rw [two _ _ z hz,one _ z hz,dot,evol z hz,dotProduct_comm]
      exact (ev z hz).2.1)
    (by
      intro i z hz
      change ⟪dir t (dir t H) z,dir (sp i) H z⟫ = _
      rw [two _ _ z hz,one _ z hz,dot,evol z hz,dotProduct_comm]
      exact (ev z hz).1 i)
    (by
      intro i j z hz
      change ⟪dir t (dir t H) z,dir (sp i) (dir (sp j) H) z⟫ =
        ⟪dir (sp i) (dir t H) z,dir (sp j) (dir t H) z⟫ + dir t (g.gamma i j) z -
          dir (sp i) (dir (sp j) g.transverse) z / 2
      simp only [two _ _ z hz,dot,evol z hz]
      rw [dotProduct_comm (rhs _ _ _),second_pairing g sym w (ga z hz) (hg z hz) (reg z hz) i j]
      simp only [secondValue,curvature,jet]
      ring)
  intro z hz
  obtain ⟨tt,xt,xx⟩ := all z hz
  refine ⟨?_,?_,?_⟩
  · change ⟪dir t H z,dir t H z⟫ = g.transverse z at tt
    simpa only [one _ z hz,dot] using tt
  · intro i
    have h : ⟪dir t H z,dir (sp i) H z⟫ = g.mixed i z := xt i
    simpa only [one _ z hz,dot,dotProduct_comm (dir t G z)] using h
  · intro i j
    have h : ⟪dir (sp i) H z,dir (sp j) H z⟫ = g.tangent i j z := xx i j
    simpa only [one _ z hz,dot] using h

/-- Actual extension with its induced metric and its centre acceleration,
all on a common neighbourhood. -/
theorem solve (ck : NormalCK (Vec n)) (g : Ambient) (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (w : Vec n) (f v : D → Vec n) (ha : analytic g 0) (hf : AnalyticAt ℝ f 0) (hv : AnalyticAt ℝ v 0)
    (hd : (gram (frame (sliceJet f v 0))).det ≠ 0) (ini : ∀ᶠ x in 𝓝 0, Initial g f v x) :
    ∃ (S : Set D) (T : Set ℝ) (G : Z → Vec n), IsOpen S ∧ 0 ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧
      AnalyticOnNhd ℝ G (S ×ˢ T) ∧ (∀ x ∈ S, G (x,0) = f x) ∧ (∀ x ∈ S, dir t G (x,0) = v x) ∧
      (∀ z ∈ S ×ˢ T, IsometryAt g G z) ∧ dir t (dir t G) 0 = rhs g w (sliceJet f v 0) := by
  obtain ⟨S,T,G,hs,s₀,ht,t₀,_,ga,tr,vel,pde⟩ := ck (rhs g w) f v hf hv (rhs_analytic g w _ ha hd)
  have center : (0 : Z) ∈ S ×ˢ T := ⟨s₀,t₀⟩
  have base := trace_jet hs t₀ ga tr vel s₀
  change jet G 0 = sliceJet f v 0 at base
  have nearReg := (jetA (ga 0 center)).continuousAt.tendsto.eventually
    (base.symm ▸ regular_near (sliceJet f v 0) hd)
  have surface : ∀ᶠ z : Z in 𝓝 0, Initial g f v z.1 :=
    continuous_fst.continuousAt.tendsto.eventually ini
  have nh : ∀ᶠ z : Z in 𝓝 0, z ∈ S ×ˢ T ∧ analytic g z ∧ (gram (frame (jet G z))).det ≠ 0 ∧ Initial g f v z.1 := by
    filter_upwards [(hs.prod ht).mem_nhds center,analytic_near ha,nearReg,surface] with z a b c d using ⟨a,b,c,d⟩
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp nh
  let U := Metric.ball (0:D) r
  let J := Metric.ball (0:ℝ) r
  have u₀ : (0 : D) ∈ U := Metric.mem_ball_self hr
  have j₀ : (0 : ℝ) ∈ J := Metric.mem_ball_self hr
  have incl (z : Z) (h : z ∈ U ×ˢ J) := ball (show dist z 0 < r from max_lt h.1 h.2)
  have pos (x) (hx : x ∈ U) := tr x (incl (x,0) ⟨hx,j₀⟩).1.1
  have speed (x) (hx : x ∈ U) := vel x (incl (x,0) ⟨hx,j₀⟩).1.1
  refine ⟨U,J,G,Metric.isOpen_ball,u₀,Metric.isOpen_ball,j₀,fun z hz => ga z (incl z hz).1,
    pos,speed,?_,(pde 0 center).trans (congrArg (rhs g w) base)⟩
  exact metric_on_cylinder g sym w f v G Metric.isOpen_ball Metric.isOpen_ball j₀
    (convex_ball (0:ℝ) r).isPreconnected (fun z hz => ga z (incl z hz).1)
    (fun z hz => (incl z hz).2.1) pos speed (fun x hx => (incl (x,0) ⟨hx,j₀⟩).2.2.2)
    (fun z hz => (incl z hz).2.2.1) (fun z hz => pde z (incl z hz).1)

end
end Conformal49.LongThreeEvolution
