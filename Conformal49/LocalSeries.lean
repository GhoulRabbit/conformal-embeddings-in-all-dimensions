import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Summation on a common open domain with summable bounds for the local
derivatives. No extension of the summands outside that domain is required. -/
namespace Conformal49.LocalSeries
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
variable {I D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {U : Set D} (uo : IsOpen U) (uc : IsPreconnected U)
    {f : I → D → V} (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    {M : ℕ → I → ℝ} (mass : ∀ n, Summable (M n))
    (bound : ∀ n i x, x ∈ U → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ M n i)
include uo uc smooth mass bound

private theorem derived (n : ℕ) {x : D} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ n (f i) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ n (f i)) x) x := by
  apply hasFDerivAt_tsum_of_isPreconnected (mass (n+1)) uo uc (x₀ := x) _ _ hx _ hx
  · intro i y hy
    have sm : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n (f i)) y :=
      ((smooth i).contDiffAt (uo.mem_nhds hy)).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    exact (sm.differentiableAt (by simp)).hasFDerivAt
  · intro i y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact bound (n+1) i y hy
  · exact Summable.of_norm_bounded _ (mass n) (fun i => bound n i x hx)

theorem jets (n : ℕ) : EqOn (iteratedFDeriv ℝ n (fun y => ∑' i, f i y))
    (fun x => ∑' i, iteratedFDeriv ℝ n (f i) x) U := by
  induction n with
  | zero =>
    intro x _
    simp_rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ D V).symm.toContinuousLinearEquiv.map_tsum
  | succ n ih =>
    intro x hx
    have near := ih.eventuallyEq_of_mem (uo.mem_nhds hx)
    have dif := (derived uo uc smooth mass bound n hx).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    rw [near.fderiv_eq,dif]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => D) V).symm.toContinuousLinearEquiv.map_tsum

theorem smooth_sum : ContDiffOn ℝ ∞ (fun y => ∑' i, f i y) U := by
  apply (contDiffOn_iff_continuousOn_differentiableOn uo.uniqueDiffOn).2
  have d (n : ℕ) : DifferentiableOn ℝ (fun x => iteratedFDerivWithin ℝ n (fun y => ∑' i, f i y) U x) U := by
    intro x hx
    apply (derived uo uc smooth mass bound n hx).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [iteratedFDerivWithin_of_isOpen n uo hy]
      exact jets uo uc smooth mass bound n hy
    · rw [iteratedFDerivWithin_of_isOpen n uo hx]
      exact jets uo uc smooth mass bound n hx
  exact ⟨fun n _ => (d n).continuousOn,fun n _ => d n⟩

theorem first {x : D} (hx : x ∈ U) : HasFDerivAt (fun y => ∑' i, f i y) (∑' i, fderiv ℝ (f i) x) x := by
  apply hasFDerivAt_tsum_of_isPreconnected (mass 1) uo uc (x₀ := x) _ _ hx _ hx
  · exact fun i y hy => (((smooth i).contDiffAt (uo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  · intro i y hy
    simpa only [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] using bound 1 i y hy
  · exact Summable.of_norm_bounded _ (mass 0) fun i => by simpa only [norm_iteratedFDeriv_zero] using bound 0 i x hx

end
end Conformal49.LocalSeries
