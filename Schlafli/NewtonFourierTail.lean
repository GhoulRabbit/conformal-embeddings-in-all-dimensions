import Mathlib.Analysis.PSeries
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Schlafli.NewtonFourierTail

abbrev Mode := Fin 3 → ℤ

/-- An integer frequency weight equivalent to the standard Japanese bracket on the three-torus. -/
noncomputable def weight (k : Mode) : ℝ := 1 + ∑ i, |(k i : ℝ)|

theorem weight_nonneg (k : Mode) : 0 ≤ weight k := by
  unfold weight
  positivity

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def low (t : ℝ) (u : Mode → E) (k : Mode) : E :=
  if weight k ≤ t then u k else 0

noncomputable def mass (j : ℕ) (u : Mode → E) (k : Mode) : ℝ :=
  (weight k ^ j * ‖u k‖)^2

noncomputable def sob (j : ℕ) (u : Mode → E) : ℝ :=
  Real.sqrt (∑' k, mass j u k)

private theorem compare {j l : ℕ} {u v : Mode → E} {c : ℝ} (hc : 0 ≤ c)
    (hs : Summable (mass j u)) (hle : ∀ k, mass l v k ≤ c^2 * mass j u k) :
    Summable (mass l v) ∧ sob l v ≤ c * sob j u := by
  have hb := hs.mul_left (c^2)
  have ha : Summable (mass l v) :=
    hb.of_nonneg_of_le (fun k => sq_nonneg _) hle
  have ht := ha.tsum_le_tsum hle hb
  simp only [tsum_mul_left] at ht
  refine ⟨ha, ?_⟩
  unfold sob
  simpa only [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] using Real.sqrt_le_sqrt ht

theorem low_gain (t : ℝ) (ht : 0 ≤ t) (j q : ℕ) (u : Mode → E)
    (hs : Summable (mass j u)) :
    Summable (mass (j+q) (low t u)) ∧ sob (j+q) (low t u) ≤ t^q * sob j u := by
  apply compare (pow_nonneg ht q) hs
  intro k
  by_cases h : weight k ≤ t
  · simp only [mass,low,if_pos h, pow_add]
    rw [← mul_pow]
    have hw := weight_nonneg k
    apply pow_le_pow_left₀ (by positivity) _ 2
    calc
      _ = weight k ^ q * (weight k ^ j * ‖u k‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nonneg k) h q)
        (mul_nonneg (pow_nonneg (weight_nonneg k) _) (norm_nonneg _))
  · simp only [mass,low,if_neg h,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem high_decay (t : ℝ) (ht : 0 < t) (j q : ℕ) (u : Mode → E)
    (hs : Summable (mass (j+q) u)) :
    Summable (mass j (u-low t u)) ∧ sob j (u-low t u) ≤ (t^q)⁻¹ * sob (j+q) u := by
  apply compare (inv_nonneg.mpr (pow_nonneg ht.le q)) hs
  intro k
  by_cases h : weight k ≤ t
  · simp only [mass,Pi.sub_apply,low,if_pos h,sub_self,norm_zero,mul_zero,
      zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hk := (lt_of_not_ge h).le
    simp only [mass,Pi.sub_apply,low,if_neg h,sub_zero,pow_add]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (pow_nonneg (weight_nonneg k) _) (norm_nonneg _)) _ 2
    rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos ht q)]
    calc
      _ = t^q * (weight k ^ j * ‖u k‖) := by ring
      _ ≤ weight k^q * (weight k^j * ‖u k‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hk q)
          (mul_nonneg (pow_nonneg (weight_nonneg k) _) (norm_nonneg _))
      _ = _ := by ring

/-- y is the current cutoff, x the preceding cutoff. A loss of four fixed
derivatives is absorbed by taking at least 3N+8 derivatives in the tail. -/
theorem adjacent_tail {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : y^2=x^3)
    (L N : ℕ) (hL : 3*N+8 ≤ L) : x^(L+4)/y^L ≤ 1/y^N := by
  have hyp : 0 < y := by linarith
  rw [div_le_div_iff₀ (pow_pos hyp _) (pow_pos hyp _),one_mul]
  apply (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hx _) (pow_nonneg hyp.le _))
    (pow_nonneg hyp.le _) (by decide : 3 ≠ 0)).mp
  calc
    (x^(L+4)*y^N)^3 = (x^3)^(L+4) * y^(N*3) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (L+4) 3]
    _ = y^(2*(L+4)+N*3) := by rw [← hxy,← pow_mul,← pow_add]
    _ ≤ y^(L*3) := pow_le_pow_right₀ hy (by omega)
    _ = _ := pow_mul y L 3

#print axioms low_gain
#print axioms high_decay
#print axioms adjacent_tail
end Schlafli.NewtonFourierTail
