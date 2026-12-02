import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Localized smoothing kernels on actual real L² spaces, including quantitative cutoff bounds. -/
namespace Schlafli.FourSmoothingKernel
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace
noncomputable section

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}

abbrev L2 {T : Type*} [MeasurableSpace T] (m : Measure T) := Lp ℝ 2 m
abbrev Rows (μ : Measure A) (ν : Measure B) := Lp (L2 μ) 2 ν

/-- The square-integrable kernel is represented by its field of L² rows. -/
def integralOperator (K : Rows μ ν) : L2 μ →L[ℝ] L2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (innerSL ℝ f).compLp K
      map_add' := fun f g => by rw [map_add, ContinuousLinearMap.add_compLp]
      map_smul' := fun c f => by simp [ContinuousLinearMap.smul_compLp] }
    ‖K‖ (fun f => by
      simpa only [innerSL_apply_norm, mul_comm] using (innerSL ℝ f).norm_compLp_le K)

theorem kernel_norm_bound (K : Rows μ ν) : ‖integralOperator K‖ ≤ ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K)
  intro f
  simpa only [integralOperator, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    innerSL_apply_norm, mul_comm] using (innerSL ℝ f).norm_compLp_le K

theorem integral_formula (K : Rows μ ν) (f : L2 μ) :
    (integralOperator K f : B → ℝ) =ᵐ[ν] fun x => ∫ y, f y * K x y ∂μ := by
  refine Filter.EventuallyEq.trans ((innerSL ℝ f).coeFn_compLp K) ?_
  filter_upwards with x
  simp only [innerSL_apply, MeasureTheory.L2.inner_def, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, mul_comm]

/-- Spatial cutoff in the output variable before taking the operator norm. -/
def cutoff (K : Rows μ ν) (s : Set B) (hs : MeasurableSet s) : Rows μ ν :=
  ((Lp.memLp K).indicator hs).toLp (s.indicator (fun x => K x))

theorem cutoff_ae (K : Rows μ ν) (s : Set B) (hs : MeasurableSet s) :
    (cutoff K s hs : B → L2 μ) =ᵐ[ν] s.indicator (fun x => K x) :=
  MemLp.coeFn_toLp _

/-- The operator norm of any kernel dominated rowwise by a cutoff kernel is bounded
by the localized square-integral of the dominating kernel. This covers smooth cutoffs
of absolute value at most one as well as the sharp indicator. -/
theorem dominated_norm (K J : Rows μ ν) {s : Set B} (hs : MeasurableSet s)
    (h : ∀ᵐ x ∂ν, ‖J x‖ ≤ ‖s.indicator (fun y => K y) x‖) :
    ‖integralOperator J‖ ≤ (eLpNorm (s.indicator (fun y => K y)) 2 ν).toReal := by
  have bound : ‖J‖ ≤ ‖cutoff K s hs‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h, cutoff_ae K s hs] with x hx he
    rwa [he]
  exact (kernel_norm_bound J).trans (bound.trans_eq (Lp.norm_toLp _ _))

/-- One measure threshold works for every dominated kernel, on every measurable support
of smaller measure. The conclusion is in the continuous-linear-map operator norm. -/
theorem small_on_small_support (K : Rows μ ν) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Set B), MeasurableSet s → ν s ≤ ENNReal.ofReal δ →
      ∀ J : Rows μ ν, (∀ᵐ x ∂ν, ‖J x‖ ≤ ‖s.indicator (fun y => K y) x‖) →
      ‖integralOperator J‖ < ε := by
  obtain ⟨δ,hδ,small⟩ := (Lp.memLp K).eLpNorm_indicator_le (by norm_num) (by norm_num) (half_pos he)
  refine ⟨δ,hδ, fun s hs hm J hJ => ?_⟩
  have realbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (small s hs hm)
  rw [ENNReal.toReal_ofReal (half_pos he).le] at realbound
  exact ((dominated_norm K J hs hJ).trans realbound).trans_lt (half_lt_self he)

/-- For a bounded smooth kernel row, the small factor is the square root of
the measure of its output support. -/
theorem bounded_row_norm (J : Rows μ ν) {s : Set B} (hs : MeasurableSet s)
    (hm : ν s ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂ν, ‖J x‖ ≤ s.indicator (fun _ => C) x) :
    ‖integralOperator J‖ ≤ C * Real.sqrt (ν.real s) := by
  have le : ‖J‖ ≤ ‖indicatorConstLp 2 hs hm C‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hm) (c := C)] with x hx he
    rw [he]
    exact hx.trans (le_abs_self _)
  refine (kernel_norm_bound J).trans (le.trans_eq ?_)
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_eq_abs, abs_of_nonneg hC,
    Real.sqrt_eq_rpow]
  norm_num

abbrev Chart := Fin 4 → ℝ

/-- In the project's four-coordinate supremum norm, the radius-r ball has
volume (2r)^4. Bounded kernel rows therefore give the explicit bound 4 C r². -/
theorem four_ball_rate (J : Rows μ (volume : Measure Chart)) (p : Chart) {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂(volume : Measure Chart), ‖J x‖ ≤ (Metric.ball p r).indicator (fun _ => C) x) :
    ‖integralOperator J‖ ≤ 4 * C * r^2 := by
  have bound := bounded_row_norm J measurableSet_ball (measure_ball_lt_top.ne) hC h
  rw [measureReal_def, Real.volume_pi_ball p hr, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)] at bound
  have root : Real.sqrt ((2*r)^4) = (2*r)^2 := by
    rw [show (2*r)^4 = ((2*r)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [root] at bound
  linarith only [bound, show C*(2*r)^2 = 4*C*r^2 by ring]

/-- A radius may be fixed before choosing the cutoff kernel, uniformly in its center. -/
theorem four_ball_small (K : Rows μ (volume : Measure Chart)) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : Chart) (r : ℝ), 0 < r → r ≤ R →
      ∀ J : Rows μ (volume : Measure Chart),
        (∀ᵐ x ∂(volume : Measure Chart), ‖J x‖ ≤
          ‖(Metric.ball p r).indicator (fun y => K y) x‖) → ‖integralOperator J‖ < ε := by
  obtain ⟨δ,hδ,hsmall⟩ := small_on_small_support K he
  refine ⟨min (1/2) (δ/2), lt_min (by norm_num) (half_pos hδ), fun p r hr hR J hj => ?_⟩
  apply hsmall _ measurableSet_ball _ J hj
  rw [Real.volume_pi_ball p hr, Fintype.card_fin]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 2*r ≤ 1 := by linarith [hR.trans (min_le_left (1/2) (δ/2))]
  have h2 : 2*r ≤ δ := by linarith [hR.trans (min_le_right (1/2) (δ/2))]
  rw [pow_succ]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h1)).trans h2

end
end Schlafli.FourSmoothingKernel

