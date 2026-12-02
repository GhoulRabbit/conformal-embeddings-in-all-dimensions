import Schlafli.FourSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace Schlafli.FourKernelRegularity

open MeasureTheory Filter Set FourSmoothingKernel
open scoped Topology ENNReal InnerProductSpace
noncomputable section

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

section CompactSource
variable [TopologicalSpace A] [BorelSpace A] [CompactSpace A] [IsFiniteMeasure μ]

/-- A scalar continuous kernel on a compact source is a continuous field of L² rows. -/
def kernelRow (k : C(Chart × A, ℝ)) (x : Chart) : L2 μ :=
  ContinuousMap.toLp 2 μ ℝ (k.curry x)

private theorem kernelRow_ae (k : C(Chart × A, ℝ)) (x : Chart) :
    (kernelRow (μ := μ) k x : A → ℝ) =ᵐ[μ] fun y => k (x,y) :=
  ContinuousMap.coeFn_toLp _ _

private theorem kernelRow_bound (k : C(Chart × A, ℝ)) (x : Chart) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ y, ‖k (x,y)‖ ≤ C) : ‖kernelRow (μ := μ) k x‖ ≤
      (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ)⁻¹) * C := by
  apply le_trans (Lp.norm_le_of_ae_bound hC ?_)
  · norm_num
  · filter_upwards [kernelRow_ae (μ := μ) k x] with y he
    simpa only [he] using bound y

/-- A jointly continuous scalar kernel on a compact source and a small four-dimensional
output ball defines an actual integral operator with the uniform r² norm bound. -/
theorem continuous_kernel_on_ball (k : C(Chart × A, ℝ)) (p : Chart) {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (bound : ∀ x ∈ Metric.ball p r, ∀ y, ‖k (x,y)‖ ≤ C) :
    ∃ T : L2 μ →L[ℝ] L2 (volume : Measure Chart),
      (∀ f : L2 μ, (T f : Chart → ℝ) =ᵐ[volume]
        (Metric.ball p r).indicator (fun x => ∫ y, f y * k (x,y) ∂μ)) ∧
      ‖T‖ ≤ 4 * ((measureUnivNNReal μ : ℝ) ^ ((2:ℝ)⁻¹) * C) * r^2 := by
  let s := Metric.ball p r
  let M := (measureUnivNNReal μ : ℝ) ^ ((2:ℝ)⁻¹) * C
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hC
  have hs : MeasurableSet s := measurableSet_ball
  have cont : Continuous (kernelRow (μ := μ) k) :=
    (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp k.curry.continuous
  have pt (x : Chart) : ‖s.indicator (kernelRow (μ := μ) k) x‖ ≤ s.indicator (fun _ => M) x := by
    by_cases hx : x ∈ s
    · simpa [indicator_of_mem hx] using kernelRow_bound (μ := μ) k x hC (bound x hx)
    · simp [indicator_of_not_mem hx]
  have mem : MemLp (s.indicator (kernelRow (μ := μ) k)) 2 volume :=
    (memLp_indicator_const 2 hs M (Or.inr measure_ball_lt_top.ne)).mono'
      (cont.aestronglyMeasurable.indicator hs) (.of_forall pt)
  let J : Rows μ (volume : Measure Chart) := mem.toLp _
  have ae_J : (J : Chart → L2 μ) =ᵐ[volume] s.indicator (kernelRow k) := mem.coeFn_toLp
  refine ⟨integralOperator J, fun f => ?_, four_ball_rate J p hr hM ?_⟩
  · refine Filter.EventuallyEq.trans (integral_formula J f) ?_
    filter_upwards [ae_J] with x hx
    by_cases h : x ∈ s
    · rw [indicator_of_mem h] at hx ⊢
      rw [hx]
      exact integral_congr_ae ((kernelRow_ae (μ := μ) k x).mono (fun y hy => congrArg (f y * ·) hy))
    · rw [indicator_of_not_mem h] at hx ⊢
      rw [hx]
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
      exact (congrArg (f y * ·) hy).trans (mul_zero _)
  · filter_upwards [ae_J] with x hx
    exact hx ▸ pt x

end CompactSource

/-- Every spatial derivative of the smoother is obtained by differentiating the
kernel row in L². Its pointwise norm costs only the input L² norm. -/
theorem smoothing_jets (k : Chart → L2 μ) (f : L2 μ) {n : ℕ} {x : Chart}
    (hk : ContDiffAt ℝ n k x) :
    ‖iteratedFDeriv ℝ n (fun z => ⟪f,k z⟫_ℝ) x‖ ≤
      ‖f‖ * ‖iteratedFDeriv ℝ n k x‖ := by
  let L := innerSL ℝ f
  have eqn := L.iteratedFDeriv_comp_left hk (le_refl (n : WithTop ℕ∞))
  change ‖iteratedFDeriv ℝ n (L ∘ k) x‖ ≤ _
  rw [eqn]
  simpa [L,innerSL_apply_norm] using L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n k x)

end
end Schlafli.FourKernelRegularity

