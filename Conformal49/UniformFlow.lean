import Conformal49.SmoothContraction
import Conformal49.SmoothFlow

/-! The characteristic initial-value problem on one explicit time strip for every
smooth field with the prescribed first derivative bound. Higher derivatives never
enter the strip size. We also control displacement and the departure from the
identity as a function of the initial point. -/
namespace Conformal49.UniformFlow
open Set Filter PathComposition TimeIntegration PathFlow
open scoped Topology ContDiff NNReal Interval
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def strip (K : ℝ) : Set (ℝ × E) := {p | |p.1| * K < 1/2}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem open_strip (K : ℝ) : IsOpen (strip (E := E) K) :=
  isOpen_lt (continuous_fst.abs.mul continuous_const) continuous_const

theorem velocity_lipschitz {f : E → E} (cf : Continuous f) {K : ℝ} (hK : 0 ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) (u v : Paths E) :
    ‖integralVelocity f cf u-integralVelocity f cf v‖ ≤ K*‖u-v‖ := by
  unfold integralVelocity
  rw [← map_sub]
  apply (integralPath_bound _).trans
  apply (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg _))).mpr
  intro s
  exact (lip (u s) (v s)).trans (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm s) hK)

theorem velocity_bound {f : E → E} (cf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (speed : ∀ y, ‖f y‖ ≤ M) (v : Paths E) : ‖integralVelocity f cf v‖ ≤ M :=
  (integralPath_bound _).trans ((ContinuousMap.norm_le _ hM).mpr (fun s => speed (v s)))

private theorem contraction {f : E → E} (cf : Continuous f) {K t : ℝ} (hK : 0 ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) (ht : |t| * K < 1/2) (c : Paths E) :
    ContractingWith (1/2:ℝ≥0) (fun v => c + t • integralVelocity f cf v) := by
  refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |t| * (K * ‖u-v‖) := mul_le_mul_of_nonneg_left (velocity_lipschitz cf hK lip u v) (abs_nonneg _)
    _ ≤ (1/2:ℝ) * ‖u-v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
    _ = _ := by norm_num

variable [ProperSpace E]

private theorem paths {f : E → E} (sf : ContDiff ℝ ∞ f) {K : ℝ} (hK : 0 ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) :
    ∃ p : ℝ × E → Paths E, ContDiffOn ℝ ∞ p (strip K) ∧ ∀ z ∈ strip K,
      p z = constantPath z.2 + z.1 • integralVelocity f sf.continuous (p z) ∧
      IsUnit (fderiv ℝ (PathFlow.residual f sf.continuous) (z.1,p z)) := by
  let V := integralVelocity f sf.continuous
  have vs : ContDiff ℝ ∞ V := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Paths E)
    (F := Paths E) integralOp).comp (post_smooth sf)
  let A (w : (ℝ × E) × Paths E) := constantPath w.1.2 + w.1.1 • V w.2
  have hs : ContDiff ℝ ∞ A := (constantPath.contDiff.comp (contDiff_snd.comp contDiff_fst)).add
    ((contDiff_fst.comp contDiff_fst).smul (vs.comp contDiff_snd))
  obtain ⟨p,sp,fix⟩ := SmoothContraction.exists_smooth (open_strip (E := E) K) hs.contDiffOn
    (fun z hz => contraction sf.continuous hK lip hz (constantPath z.2))
  refine ⟨p,sp,fun z hz => ⟨(fix z hz).symm,?_⟩⟩
  let B (w : ℝ × Paths E) := w.1 • V w.2
  have bs : ContDiff ℝ ∞ B := contDiff_fst.smul (vs.comp contDiff_snd)
  have ctr : ContractingWith (1/2:ℝ≥0) (fun v => B (z.1,v)) := by
    simpa only [zero_add] using contraction sf.continuous hK lip hz (0 : Paths E)
  obtain ⟨e,de⟩ := SmoothContraction.residual_equiv (bs.contDiffAt (x := (z.1,p z))) ctr
  change IsUnit (fderiv ℝ (SmoothContraction.residual B) (z.1,p z))
  rw [de.fderiv]
  exact e.toUnit.isUnit

/-- Quantitative endpoint data used to invert the position part of Hamilton flow. -/
structure Family (f : E → E) (K : ℝ) where
  flow : ℝ × E → E
  smooth : ContDiffOn ℝ ∞ flow (strip K)
  initial : ∀ y, flow (0,y) = y
  derivative : ∀ z ∈ strip K, HasDerivAt (fun t : ℝ => flow (t,z.2)) (f (flow z)) z.1
  displacement : ∀ (M : ℝ), 0 ≤ M → (∀ y, ‖f y‖ ≤ M) →
    ∀ z ∈ strip K, ‖flow z - z.2‖ ≤ |z.1| * M
  variation : ∀ t, |t| * K < 1/2 → ∀ x y,
    ‖(flow (t,x)-x)-(flow (t,y)-y)‖ ≤ (2*|t| * K)*‖x-y‖
  linear_error : ∀ (M : ℝ), 0 ≤ M → (∀ y, ‖f y‖ ≤ M) → ∀ z ∈ strip K,
    ‖(flow z-z.2)-z.1 • f z.2‖ ≤ (|z.1| * K) * (|z.1| * M)

theorem exists_family {f : E → E} (sf : ContDiff ℝ ∞ f) {K : ℝ} (hK : 0 ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) : Nonempty (Family f K) := by
  obtain ⟨p,sp,eqn⟩ := paths sf hK lip
  obtain ⟨fs,init,ode⟩ := SmoothFlow.endpoint_on sf (open_strip K) sp eqn
  let V := integralVelocity f sf.continuous
  have offset (z : ℝ × E) (hz : z ∈ strip K) : p z - constantPath z.2 = z.1 • V (p z) := by
    exact sub_eq_iff_eq_add.mpr ((eqn z hz).1.trans (add_comm _ _))
  refine ⟨⟨fun z => p z oneTime,fs,fun y => init y (by simp [strip]),ode,?_,?_,?_⟩⟩
  · intro M hM speed z hz
    calc
      ‖p z oneTime-z.2‖ ≤ ‖p z-constantPath z.2‖ := (p z-constantPath z.2).norm_coe_le_norm oneTime
      _ = |z.1| * ‖V (p z)‖ := by rw [offset z hz,norm_smul z.1 (V (p z)),Real.norm_eq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (velocity_bound sf.continuous hM speed _) (abs_nonneg _)
  · intro t ht x y
    let u := p (t,x)
    let v := p (t,y)
    have ou : u - constantPath x = t • V u := offset (t,x) ht
    have ov : v - constantPath y = t • V v := offset (t,y) ht
    have diff : (u-constantPath x)-(v-constantPath y) = t • (V u-V v) := by rw [ou,ov,smul_sub]
    have bd : ‖(u-constantPath x)-(v-constantPath y)‖ ≤ (|t| * K)*‖u-v‖ := by
      rw [diff,norm_smul t (V u-V v),Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (velocity_lipschitz sf.continuous hK lip u v) (abs_nonneg _)
    have chain : ‖u-v‖ ≤ ‖x-y‖ + (|t| * K)*‖u-v‖ := by
      have alg : u-v = constantPath (x-y) + ((u-constantPath x)-(v-constantPath y)) := by
        rw [map_sub]; abel
      calc
        ‖u-v‖ = _ := congrArg norm alg
        _ ≤ ‖constantPath (x-y)‖ + ‖(u-constantPath x)-(v-constantPath y)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)) bd
    have half := mul_le_mul_of_nonneg_right ht.le (norm_nonneg (u-v))
    have b2 : ‖u-v‖ ≤ 2*‖x-y‖ := by linarith
    calc
      ‖(u oneTime-x)-(v oneTime-y)‖ ≤ ‖(u-constantPath x)-(v-constantPath y)‖ :=
        ((u-constantPath x)-(v-constantPath y)).norm_coe_le_norm oneTime
      _ ≤ _ := bd
      _ ≤ (|t| * K)*(2*‖x-y‖) := mul_le_mul_of_nonneg_left b2 (mul_nonneg (abs_nonneg _) hK)
      _ = _ := by ring
  · intro M hM speed z hz
    have small : ‖p z - constantPath z.2‖ ≤ |z.1| * M := by
      rw [offset z hz,norm_smul z.1 (V (p z)),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (velocity_bound sf.continuous hM speed _) (abs_nonneg _)
    have flat : V (constantPath z.2) oneTime = f z.2 := by
      change (∫ _ in (0:ℝ)..1, f z.2) = f z.2
      simp
    have val : p z oneTime - z.2 = z.1 • V (p z) oneTime :=
      congrArg (fun v : Paths E => v oneTime) (offset z hz)
    rw [val,← flat,← smul_sub,norm_smul,Real.norm_eq_abs]
    have ve := velocity_lipschitz sf.continuous hK lip (p z) (constantPath z.2)
    calc
      _ ≤ |z.1| * (K * ‖p z-constantPath z.2‖) := mul_le_mul_of_nonneg_left
        (((V (p z)-V (constantPath z.2)).norm_coe_le_norm oneTime).trans ve) (abs_nonneg _)
      _ ≤ |z.1| * (K * (|z.1| * M)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left small hK) (abs_nonneg _)
      _ = _ := by ring

end
end Conformal49.UniformFlow
