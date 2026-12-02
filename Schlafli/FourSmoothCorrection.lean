import Schlafli.FourFixedBallCorrection
import Schlafli.FourKernelRegularity

namespace Schlafli.FourL2Cutoff
open MeasureTheory Set FourSmoothingKernel FourLocalizedInverse
open scoped InnerProductSpace
noncomputable section

private abbrev sm := (↑(⊤ : ℕ∞) : WithTop ℕ∞)

/-- For an actual L² row kernel, a single Neumann correction has a smooth representative
on the whole inner ball. The same representative satisfies all derivative estimates.
Only the datum and the kernel rows on that ball need smooth representatives. -/
theorem smooth_representative_of_kernel (c : Chart) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (J : Rows (volume : Measure Chart) (volume : Measure Chart))
    (bounded : ∀ᵐ x ∂volume, ‖J x‖ ≤ (Metric.ball c r).indicator (fun _ => C) x)
    (smallRadius : 4*C*r^2 < 1/2)
    (f : H) (g : Chart → ℝ) (k : Chart → H)
    (data_rep : ∀ᵐ x ∂volume, x ∈ Metric.ball c (r/2) → f x = g x)
    (row_rep : ∀ᵐ x ∂volume, x ∈ Metric.ball c (r/2) → J x = k x)
    (hg : ContDiffOn ℝ sm g (Metric.ball c (r/2)))
    (hk : ContDiffOn ℝ sm k (Metric.ball c (r/2))) :
    let w := correction (cutoff c r).op (integralOperator J) f
    ∃ v : Chart → ℝ, ContDiffOn ℝ sm v (Metric.ball c (r/2)) ∧
      (∀ᵐ x ∂volume, x ∈ Metric.ball c (r/2) → w x = v x) ∧
      ∀ x ∈ Metric.ball c (r/2), ∀ n : ℕ, ‖iteratedFDeriv ℝ n v x‖ ≤
        ‖iteratedFDeriv ℝ n g x‖ + 2 * ‖f‖ * ‖iteratedFDeriv ℝ n k x‖ := by
  let T := integralOperator J
  let m := cutoff c r
  let w := correction m.op T f
  have ht : ‖T‖ < 1/2 := (four_ball_rate J c hr hC bounded).trans_lt smallRadius
  have low := correction_norm m.op T m.op_norm ht f
  have hw : w = m.op f + T w := sub_eq_iff_eq_add.mp
    (correction_equation m.op T (by linarith) f)
  let L := innerSL ℝ w
  let v := fun x => g x + L (k x)
  have hL : ContDiffOn ℝ sm (fun x => L (k x)) (Metric.ball c (r/2)) :=
    L.contDiff.comp_contDiffOn hk
  refine ⟨v, hg.add hL, ?_, ?_⟩
  · have rows : (T w : Chart → ℝ) =ᵐ[volume] fun x => L (J x) :=
      (innerSL ℝ w).coeFn_compLp J
    have total := Lp.coeFn_add (m.op f) (T w)
    rw [← hw] at total
    filter_upwards [total, m.op_ae f, rows, data_rep, row_rep] with x he hme ht' hg' hk'
    intro hx
    have one : m.value x = 1 := cutoff_one c hr (Metric.ball_subset_closedBall hx)
    change w x = g x + L (k x)
    simpa [Pi.add_apply, hme, one, ht', hg' hx, hk' hx] using he
  · intro x hx n
    have nh := Metric.isOpen_ball.mem_nhds hx
    have nk : (n : WithTop ℕ∞) ≤ sm := WithTop.coe_le_coe.mpr le_top
    have hj := FourKernelRegularity.smoothing_jets (μ := (volume : Measure Chart)) k w
      (((hk.contDiffAt nh).of_le nk) : ContDiffAt ℝ n k x)
    change ‖iteratedFDeriv ℝ n (fun y => g y + L (k y)) x‖ ≤ _
    rw [iteratedFDeriv_add_apply' ((hg.contDiffAt nh).of_le nk) ((hL.contDiffAt nh).of_le nk)]
    exact (norm_add_le _ _).trans (add_le_add_left
      (hj.trans (mul_le_mul_of_nonneg_right low (norm_nonneg _))) _)

end
end Schlafli.FourL2Cutoff
