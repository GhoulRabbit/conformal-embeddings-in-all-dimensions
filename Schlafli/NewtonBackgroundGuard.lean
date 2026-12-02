import Schlafli.NewtonPhysicalBounds
import Schlafli.NewtonPointwise

namespace Schlafli.NewtonBackgroundGuard
open NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail NewtonPointwise
noncomputable section
set_option maxHeartbeats 600000

/-- Weighted Cauchy-Schwarz on the actual finite Fourier series. -/
theorem finite_weighted (s : Finset Mode) (r : ℕ) (f : Field)
    (reg : Summable (mass (r+3) (coeff f))) :
    ∑ k ∈ s, weight k^r * ‖coeff f k‖ ≤ embeddingConstant * normAt (r+3) f := by
  let a (k : Mode) := 1/(weight k)^3
  let b (k : Mode) := (weight k)^(r+3) * ‖coeff f k‖
  have split (k : Mode) : weight k^r * ‖coeff f k‖ = a k * b k := by
    have hp : 0 < weight k := by unfold weight; positivity
    dsimp [a,b]; rw [pow_add]; field_simp; ring
  calc
    _ = ∑ k ∈ s, a k*b k := Finset.sum_congr rfl fun k _ => split k
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans (mul_le_mul
      (Real.sqrt_le_sqrt (summable_inv_weight.sum_le_tsum s (fun k _ => sq_nonneg _)))
      (Real.sqrt_le_sqrt (reg.sum_le_tsum s (fun k _ => sq_nonneg _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Background derivatives through order r are controlled independently of the
cutoff. Each additional derivative costs at most one power of the cutoff. -/
theorem bounded (j r : ℕ) (T : ℝ) (ht : 1 ≤ T) (f : Field) (x : P) :
    ‖iteratedFDeriv ℝ j (lift T f) x‖ ≤
      (‖omega‖^j * T^(j-r)) * (embeddingConstant * normAt (r+3) (smooth T f)) := by
  classical
  let g := smooth T f
  have reg : Summable (mass (r+3) (coeff g)) := by
    dsimp [g]; rw [coeff_smooth]
    have h := (low_gain T (zero_le_one.trans ht) 0 (r+3) (coeff f) (parseval_zero f).1).1
    simpa only [Nat.zero_add] using h
  have terms (k : Mode) (hk : k ∈ modes T) :
      ‖iteratedFDeriv ℝ j (term (coeff f k) k) x‖ ≤
        (‖omega‖^j * T^(j-r)) * (weight k^r * ‖coeff g k‖) := by
    have same : coeff g k = coeff f k := by
      dsimp [g]; rw [coeff_smooth]; exact if_pos ((mem_modes _ _).1 hk)
    have wone : 1 ≤ weight k := by unfold weight; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have wbound : weight k^j ≤ weight k^r * T^(j-r) := by
      calc
        _ ≤ weight k^(r+(j-r)) := pow_le_pow_right₀ wone (by omega)
        _ = weight k^r * weight k^(j-r) := pow_add _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_nonneg _) ((mem_modes _ _).1 hk) _) (pow_nonneg (weight_nonneg _) _)
    rw [same]
    apply (term_bound j _ k x).trans
    calc
      _ ≤ ‖coeff f k‖ * ‖omega‖^j * (weight k^r * T^(j-r)) := mul_le_mul_of_nonneg_left wbound (by positivity)
      _ = _ := by ring
  rw [lift_sum]
  rw [iteratedFDeriv_sum (fun k (_ : k ∈ modes T) => term_smooth (n:=(j:WithTop ℕ∞)) (coeff f k) k)]
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum terms).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_weighted _ r g reg) (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans ht) _))

theorem real_bounded (j r : ℕ) (T : ℝ) (ht : 1 ≤ T) (f : Field) (x : P) :
    ‖iteratedFDeriv ℝ j (realLift T f) x‖ ≤
      (‖omega‖^j * T^(j-r)) * (embeddingConstant * normAt (r+3) (smooth T f)) := by
  rw [realLift,Complex.reCLM.iteratedFDeriv_comp_left ((lift_smooth T f (n:=(j:WithTop ℕ∞))).contDiffAt) le_rfl]
  refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  have hc : ‖Complex.reCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)).trans (bounded _ _ _ ht _ _)

#print axioms real_bounded
end
end Schlafli.NewtonBackgroundGuard
