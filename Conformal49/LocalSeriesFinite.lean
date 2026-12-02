import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Differentiation on an open domain when a series has summable derivative
bounds only through a specified finite order. Continuity at the top order
uses uniform convergence of that derivative series. -/
namespace Conformal49.LocalSeriesFinite
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {I D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {U : Set D} (uo : IsOpen U) (uc : IsPreconnected U)
    {f : I → D → V} (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    {N : ℕ} {M : ℕ → I → ℝ} (mass : ∀ n ≤ N, Summable (M n))
    (bound : ∀ n ≤ N, ∀ i x, x ∈ U → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ M n i)
include uo uc smooth mass bound

private theorem derived {n : ℕ} (hn : n < N) {x : D} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ n (f i) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ n (f i)) x) x := by
  apply hasFDerivAt_tsum_of_isPreconnected (mass (n+1) hn) uo uc (x₀ := x) _ _ hx _ hx
  · intro i y hy
    have sm : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n (f i)) y :=
      ((smooth i).contDiffAt (uo.mem_nhds hy)).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    exact (sm.differentiableAt (by simp)).hasFDerivAt
  · intro i y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact bound (n+1) hn i y hy
  · exact Summable.of_norm_bounded _ (mass n hn.le) (fun i => bound n hn.le i x hx)

theorem jets {n : ℕ} (hn : n ≤ N) : EqOn (iteratedFDeriv ℝ n (fun y => ∑' i, f i y))
    (fun x => ∑' i, iteratedFDeriv ℝ n (f i) x) U := by
  induction n with
  | zero =>
    intro x _
    simp_rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ D V).symm.toContinuousLinearEquiv.map_tsum
  | succ n ih =>
    intro x hx
    have near := (ih (Nat.le_of_succ_le hn)).eventuallyEq_of_mem (uo.mem_nhds hx)
    have dif := (derived uo uc smooth mass bound hn hx).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    rw [near.fderiv_eq,dif]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => D) V).symm.toContinuousLinearEquiv.map_tsum

theorem regular : ContDiffOn ℝ N (fun y => ∑' i, f i y) U := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn uo.uniqueDiffOn).2
  have eqn (n : ℕ) (hn : n ≤ N) (x : D) (hx : x ∈ U) :
      iteratedFDerivWithin ℝ n (fun y => ∑' i, f i y) U x = ∑' i, iteratedFDeriv ℝ n (f i) x := by
    rw [iteratedFDerivWithin_of_isOpen n uo hx]
    exact jets uo uc smooth mass bound hn hx
  constructor
  · intro n hn
    have cs (i : I) : ContinuousOn (iteratedFDeriv ℝ n (f i)) U := by
      intro x hx
      have sm : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n (f i)) x :=
        ((smooth i).contDiffAt (uo.mem_nhds hx)).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
      exact sm.continuousAt.continuousWithinAt
    exact (continuousOn_tsum cs (mass n hn) (bound n hn)).congr (eqn n hn)
  · intro n hn x hx
    apply (derived uo uc smooth mass bound hn hx).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with y hy using eqn n hn.le y hy
    · exact eqn n hn.le x hx

theorem jet_bound {n : ℕ} (hn : n ≤ N) {x : D} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ n (fun y => ∑' i, f i y) x‖ ≤ ∑' i, M n i := by
  rw [jets uo uc smooth mass bound hn hx]
  have sm := (mass n hn).of_nonneg_of_le (fun i => norm_nonneg _) (fun i => bound n hn i x hx)
  exact (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum (fun i => bound n hn i x hx) (mass n hn))

end
end Conformal49.LocalSeriesFinite
