import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Smooth pointwise composition on compact time intervals, in the uniform norm.
This lets the inverse function theorem act on entire paths with their initial
point and travel time as parameters. -/
namespace Conformal49.PathComposition
open Filter Set Metric Asymptotics
open scoped Topology ContDiff
noncomputable section

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyField (A : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) := by
  let L : C(K,E) →ₗ[ℝ] C(K,F) :=
    { toFun := fun v => ⟨fun t => A t (v t),A.continuous.clm_apply v.continuous⟩
      map_add' := by intro u v; ext t; exact (A t).map_add _ _
      map_smul' := by intro c v; ext t; exact (A t).map_smul c _ }
  apply L.mkContinuous ‖A‖
  intro v
  apply (ContinuousMap.norm_le (L v) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro t
  exact ((A t).le_opNorm (v t)).trans (mul_le_mul (A.norm_coe_le_norm t)
    (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def applyFields : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := by
  let L : C(K,E →L[ℝ] F) →ₗ[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
    { toFun := applyField
      map_add' := by intro A B; apply ContinuousLinearMap.ext; intro v; apply ContinuousMap.ext; intro t; rfl
      map_smul' := by intro c A; apply ContinuousLinearMap.ext; intro v; apply ContinuousMap.ext; intro t; rfl }
  refine LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := C(K,E →L[ℝ] F))
    (F := C(K,E) →L[ℝ] C(K,F)) L 1 ?_
  intro A
  rw [one_mul]
  apply (applyField A).opNorm_le_bound (norm_nonneg A)
  intro v
  apply (ContinuousMap.norm_le (applyField A v) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro t
  exact ((A t).le_opNorm (v t)).trans (mul_le_mul (A.norm_coe_le_norm t)
    (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def post (f : E → F) (hf : Continuous f) (v : C(K,E)) : C(K,F) := (⟨f,hf⟩ : C(E,F)).comp v

variable [ProperSpace E]

/-- Differentiating the pointwise composition in the supremum norm applies
the ordinary derivative at each point of the path. -/
theorem post_derivative {f : E → F} (hf : Differentiable ℝ f) (hd : Continuous (fderiv ℝ f))
    (u : C(K,E)) : HasFDerivAt (post f hf.continuous)
      (applyField (post (fderiv ℝ f) hd u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply IsLittleO.of_bound
  intro ε he
  let S := closedBall (0:E) (‖u‖+1)
  have uc := (isCompact_closedBall (0:E) (‖u‖+1)).uniformContinuousOn_of_continuous hd.continuousOn
  obtain ⟨δ,hδ,same⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  let r := min δ 1 / 2
  have hr : 0 < r := half_pos (lt_min hδ one_pos)
  have ltR : r < min δ 1 := half_lt_self (lt_min hδ one_pos)
  apply Metric.eventually_nhds_iff_ball.mpr
  refine ⟨r,hr,?_⟩
  intro h near
  have small : ‖h‖ < r := by simpa [Metric.mem_ball] using near
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg h))).mpr
  intro t
  have uS : u t ∈ S := by
    rw [show S = closedBall 0 (‖u‖+1) from rfl,Metric.mem_closedBall,dist_zero_right]
    linarith [u.norm_coe_le_norm t]
  have contained {y : E} (m : y ∈ ball (u t) r) : y ∈ S := by
    change dist y 0 ≤ ‖u‖+1
    calc
      dist y 0 ≤ dist y (u t) + dist (u t) 0 := dist_triangle _ _ _
      _ ≤ ‖u‖ + 1 := by
        rw [dist_zero_right]
        have dy := Metric.mem_ball.mp m
        linarith [u.norm_coe_le_norm t,ltR.trans_le (min_le_right δ 1)]
  have bound (y : E) (hy : y ∈ ball (u t) r) :
      ‖fderiv ℝ f y - fderiv ℝ f (u t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (same y (contained hy) (u t) uS ((Metric.mem_ball.mp hy).trans
      (ltR.trans_le (min_le_left δ 1)))).le
  have last : u t + h t ∈ ball (u t) r := by
    simpa [Metric.mem_ball,dist_eq_norm] using (h.norm_coe_le_norm t).trans_lt small
  have est := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => hf y) bound
    (convex_ball (u t) r) (mem_ball_self hr) last
  change ‖f (u t + h t) - f (u t) - (fderiv ℝ f (u t)) (h t)‖ ≤ ε * ‖h‖
  simpa only [add_sub_cancel_left] using est.trans
    (mul_le_mul_of_nonneg_left (show ‖u t + h t - u t‖ ≤ ‖h‖ by simpa using h.norm_coe_le_norm t) he.le)

private theorem post_finite (n : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (post (K := K) f hf.continuous) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp (⟨f,hf.continuous⟩ : C(E,F)))
  | succ n ih =>
    have d := contDiff_infty_iff_fderiv.mp hf
    have deriv := post_derivative (K := K) d.1 d.2.continuous
    have eqn : fderiv ℝ (post (K := K) f hf.continuous) =
      fun u => (applyFields (K := K) (E := E) (F := F)) (post (fderiv ℝ f) d.2.continuous u) := funext fun u => (deriv u).fderiv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,eqn]
    refine ⟨fun u => (deriv u).differentiableAt,by simp,?_⟩
    let L : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := applyFields
    have lSmooth := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := C(K,E →L[ℝ] F)) (F := C(K,E) →L[ℝ] C(K,F)) L
    have previous : ContDiff ℝ n (post (K := K) (fderiv ℝ f) d.2.continuous) := ih d.2
    exact lSmooth.comp previous

theorem post_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (post (K := K) f hf.continuous) :=
  contDiff_infty.mpr fun n => post_finite n hf

end
end Conformal49.PathComposition
