import Conformal49.TorusFourier
import Conformal49.OscillatoryEstimates
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The actual four-dimensional integer frequency grid, including absolute
summability of its eighth inverse power and explicit plane wave characters. -/
namespace Conformal49.FrequencyGrid
open Set Filter Matrix MeasureTheory
open TorusFourier OscillatoryEstimates
open scoped BigOperators Topology ContDiff
noncomputable section

def radius (k : Mode) := max 1 ‖angular k‖

theorem radius_ge (k : Mode) : 1 ≤ radius k := le_max_left _ _

theorem radius_pos (k : Mode) : 0 < radius k := zero_lt_one.trans_le (radius_ge k)

private def line (z : ℤ) : ℝ := 1/(1+|(z:ℝ)|)^2

private theorem line_summable : Summable line := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
  have s : Summable (fun n : ℕ => 1/(1+(n:ℝ))^2) := h.congr (fun n => by simp [add_comm])
  exact Summable.of_nat_of_neg (by simpa [line] using s) (by simpa [line] using s)

private theorem products (n : ℕ) : Summable (fun k : Fin n → ℤ => ∏ i, line (k i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
    have h := line_summable.mul_of_nonneg ih (fun i => by simp only [line]; positivity)
      (fun k => Finset.prod_nonneg (fun i _ => by simp only [line]; positivity))
    apply e.summable_iff.mp
    apply h.congr
    intro k
    dsimp only [Function.comp_apply,e,Fin.consEquiv_apply]
    rw [Fin.prod_univ_succ]
    simp

theorem inverse_summable : Summable (fun k : Mode => 1 / (radius k)^8) := by
  have decay : Summable (fun k : Mode => 1/(1+‖vec k‖)^8) := by
    apply (products 4).of_nonneg_of_le (fun _ => by positivity)
    intro k
    calc
      1/(1+‖vec k‖)^8 = ∏ _i : Fin 4, (1/(1+‖vec k‖)^2) := by
        simp only [Finset.prod_const,Finset.card_fin,one_div,inv_pow,← pow_mul]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact add_le_add_left (norm_le_pi_norm (vec k) i) 1)
  apply (decay.mul_left ((2:ℝ)^8)).of_nonneg_of_le (fun k => by have := radius_pos k; positivity)
  intro k
  have vel : ‖vec k‖ ≤ ‖angular k‖ := by
    rw [angular,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  have cap : ‖angular k‖ ≤ radius k := le_max_right _ _
  have lim : 1+‖vec k‖ ≤ 2*radius k := by linarith [radius_ge k]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖vec k‖) lim 8
  have rp := radius_pos k
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [mul_pow] using hp

def direction (k : Mode) : X := if k = 0 then fun _ => 1 else ‖angular k‖⁻¹ • angular k

private theorem lower {k : Mode} (nz : k ≠ 0) : 1 ≤ ‖angular k‖ := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have one : (1:ℝ) ≤ |(k i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have lim := norm_le_pi_norm (vec k) i
  change |(k i:ℝ)| ≤ ‖vec k‖ at lim
  rw [angular,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (one.trans lim).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three]))

theorem direction_unit (k : Mode) : direction k ∈ Metric.sphere (0:X) 1 := by
  rw [mem_sphere_zero_iff_norm]
  by_cases hz : k = 0
  · simp [direction,hz,pi_norm_const]
  · have pos := zero_lt_one.trans_le (lower hz)
    simp [direction,hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']

theorem restore {k : Mode} (hz : k ≠ 0) : radius k • direction k = angular k := by
  have h := lower hz
  have pos := zero_lt_one.trans_le h
  simp [direction,hz,radius,max_eq_right h,smul_smul,pos.ne']

theorem wave_character {k : Mode} (hz : k ≠ 0) (x : X) :
    oscillation (radius k) (direction k ⬝ᵥ x) = UnitAddTorus.mFourier k (descend x) := by
  rw [character,← restore hz,smul_dotProduct,smul_eq_mul]
  simp only [oscillation,frequency,Complex.ofReal_mul]
  congr 1; ring

end
end Conformal49.FrequencyGrid
