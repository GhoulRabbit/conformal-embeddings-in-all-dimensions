import Schlafli.FilteredEnergyPair

namespace Schlafli.FullCutoffBound
open FilteredGenerator FilteredEvolution CutoffCommutator FourierSchur Filter
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- All intermediate modes are summed before estimating the windowed energy.
The inputs have finite support; the coefficients may have infinite support. -/
theorem full_after_generator (S U : Finset Freq) (P K : Freq → Freq → E →L[ℂ] E)
    (u : Freq → E) {C A N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hn : 1 ≤ N)
    (dk : ∀ m ∈ U, ∀ k, ‖K m k‖ ≤ C*latticeWeight 4 (m-k))
    (dp : ∀ m, ∀ k ∈ S, ‖P m k‖ ≤ A*weight k*latticeWeight 4 (m-k)) :
    let σ := fun k => profile (N⁻¹ • coord k)
    let term := fun m k => (((σ k-σ m : ℝ) : ℂ)) • (K m k) (perform S P u k)
    (∀ m ∈ U, Summable (term m)) ∧
    ∑ m ∈ U, ‖∑' k, term m k‖^2 ≤
      (4*C*(∑' d, latticeWeight 3 d))^2 *
      ((A*(∑' d, latticeWeight 3 d))^2 * ∑ k ∈ S, ‖u k‖^2) := by
  intro σ term
  have ls := latticeWeight_summable (by decide : 3 ≤ 4)
  let R := ∑' d, latticeWeight 4 d
  let B := ∑ k ∈ S, A*weight k*R*‖u k‖
  have bd (m : Freq) : ‖perform S P u m‖ ≤ B := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    have l : latticeWeight 4 (m-k) ≤ R := ls.le_tsum (m-k) (fun d _ => latticeWeight_nonneg _ d)
    have w : 0 ≤ weight k := by unfold weight; positivity
    exact ((P m k).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((dp m k hk).trans (mul_le_mul_of_nonneg_left l (mul_nonneg ha w))) (norm_nonneg _))
  have smoothSum (m : Freq) (hm : m ∈ U) : Summable (term m) := by
    have ls' := ls.comp_injective (i := fun k => m-k) (fun _ _ h => sub_right_inj.mp h)
    apply Summable.of_norm_bounded _ ((ls'.mul_left C).mul_right B)
    intro k
    have rk := profile_range (N⁻¹ • coord k)
    have rm := profile_range (N⁻¹ • coord m)
    have gap : |σ k-σ m| ≤ 1 := abs_le.mpr ⟨by dsimp [σ]; linarith [rk.1,rm.2],
      by dsimp [σ]; linarith [rk.2,rm.1]⟩
    calc
      ‖term m k‖ = |σ k-σ m| * ‖(K m k) (perform S P u k)‖ := by
        simp only [term, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖(K m k) (perform S P u k)‖ := mul_le_of_le_one_left (norm_nonneg _) gap
      _ ≤ (C*latticeWeight 4 (m-k))*B :=
        ((K m k).le_opNorm _).trans (mul_le_mul (dk m hm k) (bd k) (norm_nonneg _)
          (mul_nonneg hc (latticeWeight_nonneg _ _)))
  refine ⟨smoothSum, ?_⟩
  have lim : Tendsto (fun T : Finset Freq => ∑ m ∈ U, ‖∑ k ∈ T, term m k‖^2) atTop
      (𝓝 (∑ m ∈ U, ‖∑' k, term m k‖^2)) :=
    tendsto_finset_sum _ fun m hm => (smoothSum m hm).hasSum.norm.pow 2
  apply le_of_tendsto' lim
  intro T
  exact commutator_after_generator S T U P K u hc ha hn (fun m hm k _ => dk m hm k)
    (fun m _ k hk => dp m k hk)

#print axioms full_after_generator
end
end Schlafli.FullCutoffBound
