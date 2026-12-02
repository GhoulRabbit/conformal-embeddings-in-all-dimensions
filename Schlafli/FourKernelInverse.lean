import Schlafli.FourSmoothCorrection

namespace Schlafli.FourL2Cutoff
open MeasureTheory Set FourSmoothingKernel FourLocalizedInverse
noncomputable section

private abbrev sm := (↑(⊤ : ℕ∞) : WithTop ℕ∞)

/-- An explicit fixed radius for an entire family of localized smoothing kernels. -/
def kernelRadius (C r₀ : ℝ) : ℝ := min (r₀/2) (min 1 (1/(8*(C+1))))

theorem kernelRadius_pos {C r₀ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 < r₀) :
    0 < kernelRadius C r₀ := lt_min (half_pos hr₀) (lt_min zero_lt_one (by positivity))

private theorem kernel_small_at_radius {C r r₀ : ℝ} (hC : 0 ≤ C)
    (hr : 0 < r) (hl : r ≤ kernelRadius C r₀) : 4*C*r^2 < 1/2 := by
  have h1 := (hl.trans (min_le_right ..)).trans (min_le_left ..)
  have h2 := (hl.trans (min_le_right ..)).trans (min_le_right ..)
  have hd : 0 < 8*(C+1) := by positivity
  have h3 := (le_div_iff₀ hd).mp h2
  have h4 : r*r ≤ r := mul_le_of_le_one_right hr.le h1
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ)≤4) hC)
  nlinarith

/-- One correction on an explicit radius is exact on the closed core and smooth on the
larger inner ball. The constants use the common row bound, even when the family of errors
is not assumed collectively compact. The bounds for every derivative concern the same v. -/
theorem kernel_inverse_on_fixed_ball (c : Chart) {r r₀ C : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hradius : r ≤ kernelRadius C r₀) (P : H → H)
    (J : Rows (volume : Measure Chart) (volume : Measure Chart))
    (bounded : ∀ᵐ x ∂volume, ‖J x‖ ≤ (Metric.ball c r).indicator (fun _ => C) x)
    (defect : ∀ f, integralOperator J f =
      (cutoff c r).op ((cutoff c (2*r)).op f - P ((cutoff c (2*r)).op f))) :
    let W := correction (cutoff c r).op (integralOperator J)
    ‖W‖ ≤ 2 ∧
    (∀ f : H, ∀ᵐ x ∂volume, x ∈ Metric.closedBall c (r/4) → P (W f) x = f x) ∧
    ∀ (f : H) (g : Chart → ℝ) (k : Chart → H),
      (∀ᵐ x ∂volume, x ∈ Metric.ball c (r/2) → f x = g x) →
      (∀ᵐ x ∂volume, x ∈ Metric.ball c (r/2) → J x = k x) →
      ContDiffOn ℝ sm g (Metric.ball c (r/2)) → ContDiffOn ℝ sm k (Metric.ball c (r/2)) →
      ∃ v : Chart → ℝ, ContDiffOn ℝ sm v (Metric.ball c (r/2)) ∧
        (∀ᵐ x ∂volume, x ∈ Metric.ball c (r/2) → W f x = v x) ∧
        ∀ x ∈ Metric.ball c (r/2), ∀ n : ℕ, ‖iteratedFDeriv ℝ n v x‖ ≤
          ‖iteratedFDeriv ℝ n g x‖ + 2 * ‖f‖ * ‖iteratedFDeriv ℝ n k x‖ := by
  have hs := kernel_small_at_radius hC hr hradius
  have ht := (four_ball_rate J c hr hC bounded).trans_lt hs
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (correction_norm _ _ (cutoff c r).op_norm ht), ?_, ?_⟩
  · exact exact_on_chart_ball c hr P _ defect (by linarith)
  · exact fun f g k => smooth_representative_of_kernel c hr hC J bounded hs f g k

end
end Schlafli.FourL2Cutoff
