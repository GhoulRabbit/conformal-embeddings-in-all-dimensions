import Schlafli.FilteredEvolution
import Schlafli.GalerkinCoercivity

namespace Schlafli.FilteredGenerator
open FourierSchur CutoffCommutator FilteredEvolution
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem wp (k : Freq) : 0 < weight k := by unfold weight; positivity

private theorem weight_triangle (k m : Freq) : weight k ≤ weight m * weight (m-k) := by
  have eq : coord m - coord k = coord (m-k) := by ext <;> simp [coord]
  have h := norm_sub_norm_le (coord k) (coord m)
  rw [norm_sub_rev,eq] at h
  unfold weight
  nlinarith only [h,mul_nonneg (norm_nonneg (coord m)) (norm_nonneg (coord (m-k)))]

private theorem absorb (k : Freq) : weight k * latticeWeight 4 k = latticeWeight 3 k := by
  have rad : ‖coord k‖ = ((max k.1.natAbs k.2.natAbs : ℕ):ℝ) := by
    simp [coord,Prod.norm_def,Real.norm_eq_abs,Nat.cast_max,Int.cast_natAbs]
  unfold weight latticeWeight
  rw [rad]
  have h : (0:ℝ) < 1+(max k.1.natAbs k.2.natAbs : ℕ) := by positivity
  field_simp
  <;> ring

def perform (S : Finset Freq) (P : Freq → Freq → E →L[ℂ] E) (u : Freq → E) (m : Freq) :=
  ∑ k ∈ S, P m k (u k)

/-- A spatial first-order operator maps unweighted square summable
amplitudes to order minus one. Neither frequency window enters the constant. -/
theorem first_order (S T : Finset Freq) (P : Freq → Freq → E →L[ℂ] E) (u : Freq → E)
    {C : ℝ} (hc : 0 ≤ C) (dec : ∀ m ∈ T, ∀ k ∈ S, ‖P m k‖ ≤ C * weight k * latticeWeight 4 (m-k)) :
    ∑ m ∈ T, (‖perform S P u m‖/weight m)^2 ≤
      (C*∑' d, latticeWeight 3 d)^2 * ∑ k ∈ S, ‖u k‖^2 := by
  let A (m k : Freq) := (((weight m)⁻¹:ℝ):ℂ) • P m k
  have bound (m : Freq) (hm : m ∈ T) (k : Freq) (hk : k ∈ S) :
      ‖A m k‖ ≤ C*latticeWeight 3 (m-k) := by
    rw [show ‖A m k‖ = (weight m)⁻¹ * ‖P m k‖ by unfold A; rw [norm_smul (((weight m)⁻¹:ℝ):ℂ) (P m k),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (wp m))]]
    rw [inv_mul_eq_div,div_le_iff₀ (wp m),← absorb (m-k)]
    apply (dec m hm k hk).trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_triangle k m) hc)
      (latticeWeight_nonneg 4 (m-k))
    nlinarith only [hh]
  have eq (m : Freq) : ‖∑ k ∈ S, A m k (u k)‖ = ‖perform S P u m‖/weight m := by
    simp [A,perform,← Finset.smul_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (wp m),div_eq_inv_mul]
  simpa only [eq] using polynomial_lattice_l2 (by decide : 3 ≤ 3) hc S T A bound u

/-- The error term [J_N,S] L is bounded on L² uniformly in the cutoff:
the one derivative of L is absorbed by the change of the multiplier.
This is for the same two-sided frequency profile as the projected IVP. -/
theorem commutator_after_generator (S T U : Finset Freq) (P K : Freq → Freq → E →L[ℂ] E)
    (u : Freq → E) {C A N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hn : 1 ≤ N)
    (dk : ∀ m ∈ U, ∀ k ∈ T, ‖K m k‖ ≤ C*latticeWeight 4 (m-k))
    (dp : ∀ m ∈ T, ∀ k ∈ S, ‖P m k‖ ≤ A * weight k * latticeWeight 4 (m-k)) :
    ∑ m ∈ U, ‖∑ k ∈ T, ((profile (N⁻¹ • coord k)-profile (N⁻¹ • coord m):ℝ):ℂ) •
        (K m k) (perform S P u k)‖^2 ≤
    (4*C*(∑' d, latticeWeight 3 d))^2 *
        ((A*(∑' d, latticeWeight 3 d))^2 * ∑ k ∈ S, ‖u k‖^2) := by
  have h := uniform_cutoff profile (L:=1) (by norm_num) hc hn (fun x y => by simpa using profile_lip x y)
    profile_range profile_outer T U K dk (perform S P u)
  norm_num at h
  simpa only [Complex.ofReal_sub] using h.trans (mul_le_mul_of_nonneg_left (first_order S T P u ha dp) (sq_nonneg _))

#print axioms first_order
#print axioms commutator_after_generator
end
end Schlafli.FilteredGenerator


