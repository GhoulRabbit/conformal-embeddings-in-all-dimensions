import Conformal49.FrequencyGrid

/-! A ninth inverse power at a fixed transport depth suffices to gain one
spatial derivative when summing over the frequency lattice.  The slow scale
and the Fourier scale are kept separate in the estimate. -/
namespace Conformal49.FiniteDepthSummation
open TorusFourier FrequencyGrid
noncomputable section

def latticeMass : ℝ := ∑' k : Mode, 1 / radius k ^ 8

theorem latticeMass_nonneg : 0 ≤ latticeMass :=
  tsum_nonneg fun k => div_nonneg zero_le_one (pow_nonneg (radius_pos k).le _)

private theorem split_power {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (m : ℕ) :
    (p + r)^m ≤ 2^m * (p^m + r^m) := by
  rcases le_total p r with h | h
  · calc
      _ ≤ (2*r)^m := pow_le_pow_left₀ (add_nonneg hp hr) (by linarith) _
      _ = 2^m*r^m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hp _)) (by positivity)
  · calc
      _ ≤ (2*p)^m := pow_le_pow_left₀ (add_nonneg hp hr) (by linarith) _
      _ = 2^m*p^m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hr _)) (by positivity)

theorem mode_bound {p r c B D : ℝ} (hp : 0 ≤ p) (hr : 1 ≤ r) (hc : 0 ≤ c)
    {m n : ℕ} (hm : m ≤ n+1) (low : c ≤ B) (high : c*r^n ≤ D) :
    c*(p+r)^m/r^9 ≤ (2^m*(B*p^m+D))*(1/r^8) := by
  have rpos : 0 < r := zero_lt_one.trans_le hr
  have lo : c*p^m ≤ B*p^m*r := (mul_le_mul_of_nonneg_right low (pow_nonneg hp _)).trans
    (le_mul_of_one_le_right (mul_nonneg (hc.trans low) (pow_nonneg hp _)) hr)
  have hi : c*r^m ≤ D*r := calc
    _ ≤ c*r^(n+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hm) hc
    _ = (c*r^n)*r := by rw [pow_succ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right high rpos.le
  have both : c*(p+r)^m ≤ (2^m*(B*p^m+D))*r := calc
    _ ≤ c*(2^m*(p^m+r^m)) := mul_le_mul_of_nonneg_left (split_power hp rpos.le m) hc
    _ = 2^m*(c*p^m+c*r^m) := by ring
    _ ≤ 2^m*(B*p^m*r+D*r) := mul_le_mul_of_nonneg_left (add_le_add lo hi) (by positivity)
    _ = _ := by ring
  rw [mul_one_div,div_le_div_iff₀ (pow_pos rpos _) (pow_pos rpos _)]
  calc
    _ ≤ ((2^m*(B*p^m+D))*r)*r^8 := mul_le_mul_of_nonneg_right both (pow_nonneg rpos.le _)
    _ = _ := by ring

theorem mass_bound {p B D : ℝ} (hp : 0 ≤ p) {c : Mode → ℝ}
    (nn : ∀ k, 0 ≤ c k) {m n : ℕ} (hm : m ≤ n+1)
    (low : ∀ k, c k ≤ B) (high : ∀ k, c k*radius k^n ≤ D) :
    let weight (k : Mode) := c k*(p+radius k)^m/radius k^9
    Summable weight ∧ ∑' k, weight k ≤ 2^m*(B*p^m+D)*latticeMass := by
  dsimp only
  have cap (k : Mode) := mode_bound hp (radius_ge k) (nn k) hm (low k) (high k)
  have sm := inverse_summable.mul_left (2^m*(B*p^m+D))
  have s := sm.of_nonneg_of_le (fun k => div_nonneg
    (mul_nonneg (nn k) (pow_nonneg (add_nonneg hp (radius_pos k).le) _)) (pow_nonneg (radius_pos k).le _)) cap
  refine ⟨s,(s.tsum_le_tsum cap sm).trans_eq ?_⟩
  rw [tsum_mul_left,latticeMass]

end
end Conformal49.FiniteDepthSummation
