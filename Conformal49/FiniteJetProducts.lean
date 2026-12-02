import Conformal49.FiniteJetCalculus
import Mathlib.Data.Nat.Choose.Sum

/-! Finite-order norm estimates for linear functions and bilinear operations
on a fixed open set. The second factor enters the bound linearly. -/
namespace Conformal49.FiniteJetProducts
open Set PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section

variable {X E F Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem linear (L : X →L[ℝ] E) {U : Set X} (n : ℕ) {M : ℝ}
    (ln : ‖L‖ ≤ M) (size : ∀ x ∈ U, ‖L x‖ ≤ M) : JetsOn U L n M := by
  intro k _ x hx
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact size x hx
  | succ k =>
    have df : fderiv ℝ L = fun _ => L := funext fun t => L.fderiv
    rw [← norm_iteratedFDeriv_fderiv,df]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; exact ln
    | succ k => rw [iteratedFDeriv_succ_const]; simpa using (norm_nonneg L).trans ln

theorem bilinear {U : Set X} (uo : IsOpen U) (b : E →L[ℝ] F →L[ℝ] Z)
    {f : X → E} {g : X → F} (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U)
    (n : ℕ) {A B : ℝ} (an : 0 ≤ A) (bn : 0 ≤ B)
    (jf : JetsOn U f n A) (jg : JetsOn U g n B) :
    JetsOn U (fun x => b (f x) (g x)) n ((‖b‖*(2:ℝ)^n*A)*B) := by
  intro m hm x hx
  have bd := b.norm_iteratedFDerivWithin_le_of_bilinear sf sg uo.uniqueDiffOn hx (n := m)
    (WithTop.coe_le_coe.mpr le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ uo hx] at bd
  have total : (∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)) = (2:ℝ)^m := by
    exact_mod_cast Nat.sum_range_choose m
  apply bd.trans
  calc
    _ ≤ ‖b‖ * ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ)*A*B := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg b)
      apply Finset.sum_le_sum
      intro i hi
      have im : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (jf _ (im.trans hm) x hx) (by positivity))
        (jg _ ((Nat.sub_le ..).trans hm) x hx) (norm_nonneg _) (by positivity)
    _ = (‖b‖*(2:ℝ)^m*A)*B := by rw [← Finset.sum_mul,← Finset.sum_mul,total]; ring
    _ ≤ _ := by gcongr; norm_num

end
end Conformal49.FiniteJetProducts
