import Schlafli.FourL2Cutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A fixed inner ball and a bounded correction for an entire family of localized defects. -/
namespace Schlafli.FourL2Cutoff
open MeasureTheory Set FourSmoothingKernel FourLocalizedInverse
noncomputable section

private def bumpAt (c : Chart) (r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r/2, r, half_pos hr, half_lt_self hr⟩

/-- The smooth cutoff with inner radius r/2 and outer radius r in the actual chart. -/
def cutoff (c : Chart) (r : ℝ) : Multiplier :=
  if hr : 0 < r then
    let b := bumpAt c r hr
    ⟨b, b.continuous.measurable, fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg' x)]
      exact b.le_one⟩
  else ⟨fun _ => 0, measurable_const, fun _ => by simp⟩

theorem cutoff_smooth (c : Chart) (r : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (cutoff c r).value := by
  by_cases hr : 0 < r
  · simpa [cutoff, hr] using (bumpAt c r hr).contDiff (n := ⊤)
  · simpa [cutoff, hr] using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Chart => (0:ℝ)))

theorem cutoff_zero (c : Chart) {r : ℝ} (hr : 0 < r) {x : Chart}
    (hx : x ∉ Metric.ball c r) : (cutoff c r).value x = 0 := by
  simpa [cutoff, hr] using (bumpAt c r hr).zero_of_le_dist (not_lt.mp hx)

theorem cutoff_one (c : Chart) {r : ℝ} (hr : 0 < r) {x : Chart}
    (hx : x ∈ Metric.closedBall c (r/2)) : (cutoff c r).value x = 1 := by
  simpa [cutoff, hr] using (bumpAt c r hr).one_of_mem_closedBall hx

private theorem nested_values (c : Chart) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s/2)
    (x : Chart) (hx : (cutoff c r).value x ≠ 0) : (cutoff c s).value x = 1 := by
  have inside : x ∈ Metric.ball c r := by
    by_contra h
    exact hx (cutoff_zero c hr h)
  exact cutoff_one c (by linarith) ((Metric.mem_ball.mp inside).le.trans hrs)

private theorem nested_ops (φ ψ : Multiplier) (h : ∀ x, φ.value x ≠ 0 → ψ.value x = 1) (f : H) :
    φ.op (ψ.op f) = φ.op f ∧ ψ.op (φ.op f) = φ.op f := by
  constructor
  · apply Lp.ext
    filter_upwards [φ.op_ae (ψ.op f), ψ.op_ae f, φ.op_ae f] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    by_cases hz : φ.value x = 0 <;> simp [hz, h x]
  · apply Lp.ext
    filter_upwards [ψ.op_ae (φ.op f), φ.op_ae f] with x h₁ h₂
    rw [h₁,h₂]
    by_cases hz : φ.value x = 0 <;> simp [hz, h x]

/-- Uniform L² bound for a contractive cutoff and a remainder of norm below one half. -/
theorem correction_norm (middle K : Op H) (hm : ‖middle‖ ≤ 1) (hk : ‖K‖ < 1/2)
    (f : H) : ‖correction middle K f‖ ≤ 2 * ‖f‖ := by
  let w := correction middle K f
  have hw : w = middle f + K w :=
    sub_eq_iff_eq_add.mp (correction_equation middle K (by linarith) f)
  have low : ‖middle f‖ ≤ ‖f‖ :=
    (middle.le_opNorm f).trans (by simpa using mul_le_mul_of_nonneg_right hm (norm_nonneg f))
  have b : ‖w‖ ≤ ‖middle f‖ + ‖K w‖ := by
    calc ‖w‖ = ‖middle f + K w‖ := congrArg norm hw
         _ ≤ _ := norm_add_le _ _
  have k := (K.le_opNorm w).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg w))
  change ‖w‖ ≤ _
  linarith

/-- A bounded extension of the localized defect gives an exact equation on the closed
core of the chart. The cutoffs and the working domain are independent of the input. -/
theorem exact_on_chart_ball (c : Chart) {r : ℝ} (hr : 0 < r) (P : H → H) (K : Op H)
    (defect : ∀ f, K f = (cutoff c r).op ((cutoff c (2*r)).op f - P ((cutoff c (2*r)).op f)))
    (hk : ‖K‖ < 1) (f : H) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall c (r/4) →
      P (correction (cutoff c r).op K f) x = f x := by
  let inner := cutoff c (r/2)
  let middle := cutoff c r
  let outer := cutoff c (2*r)
  let W := correction middle.op K
  have hin := nested_ops inner middle (nested_values c (half_pos hr) le_rfl)
  have hout := nested_ops middle outer (nested_values c hr (by linarith))
  have exactInner : inner.op (P (W f)) = inner.op f :=
    exact_on_inner inner.op middle.op outer.op K (P) (fun v => (hin v).1) (fun v => (hout v).2)
      defect
      hk f
  have hp := inner.op_ae (P (W f))
  rw [exactInner] at hp
  filter_upwards [hp, inner.op_ae f] with x hp hf
  intro hx
  have hi : inner.value x = 1 := cutoff_one c (half_pos hr) (by
    convert hx using 2; ring)
  rw [hi, one_mul] at hp hf
  exact hp.symm.trans hf


/-- A jointly compact error family with the local parametrix identity has one working ball
for all backgrounds. The same bounded linear correction works for every right-hand side.
The equation holds almost everywhere on the closed inner ball. -/
theorem fixed_ball_corrections {Z : Type*} (c : Chart) (P : Z → H → H) (errors : Z → Op H)
    {compactSet : Set H} (hc : IsCompact compactSet)
    (range : ∀ z x, ‖x‖ = 1 → errors z x ∈ compactSet)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (defect : ∀ r ∈ Ioo 0 r₀, ∀ z f,
      (cutoff c r).op (errors z ((cutoff c (2*r)).op f)) =
      (cutoff c r).op ((cutoff c (2*r)).op f - P z ((cutoff c (2*r)).op f))) :
    ∃ R ∈ Ioo 0 r₀, ∀ r ∈ Ioo 0 R, ∀ z, ∃ W : Op H, ‖W‖ ≤ 2 ∧
      ∀ f : H, ∀ᵐ x ∂volume, x ∈ Metric.closedBall c (r/4) → P z (W f) x = f x := by
  obtain ⟨s, hs, small⟩ := small_compact_family (cutoff c) (fun _ => c)
    (fun _ hr _ outside => cutoff_zero c hr outside) errors hc range (show (0:ℝ)<1/2 by norm_num)
  refine ⟨min s (r₀/2), ⟨lt_min hs (half_pos hr₀), (min_le_right ..).trans_lt (half_lt_self hr₀)⟩, ?_⟩
  intro r hr z
  let middle := cutoff c r
  let outer := cutoff c (2*r)
  let K := (middle.op.comp (errors z)).comp outer.op
  have hsmall := small r ⟨hr.1,hr.2.trans_le (min_le_left ..)⟩ z
  have hk : ‖K‖ < 1/2 := by
    calc ‖K‖ ≤ ‖middle.op.comp (errors z)‖ * ‖outer.op‖ := ContinuousLinearMap.opNorm_comp_le _ _
         _ ≤ ‖middle.op.comp (errors z)‖ := mul_le_of_le_one_right (norm_nonneg _) outer.op_norm
         _ < _ := hsmall
  let W := correction middle.op K
  refine ⟨W, ContinuousLinearMap.opNorm_le_bound W (by norm_num)
    (correction_norm middle.op K middle.op_norm hk), ?_⟩
  exact exact_on_chart_ball c hr.1 (P z) K
    (fun v => defect r ⟨hr.1, by linarith [hr.2.trans_le (min_le_right s (r₀/2))]⟩ z v)
    (by linarith)

end
end Schlafli.FourL2Cutoff
