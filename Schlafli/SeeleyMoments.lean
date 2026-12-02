import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Schlafli.SeeleyMoments
open Polynomial Filter
open scoped Polynomial Topology BigOperators
noncomputable section

def poly (n : ℕ) : ℝ[X] := ∏ k ∈ Finset.range n,
  C (((2:ℝ)^n-2^k)⁻¹) * (X-C (2^k))

private theorem node_increase {k n : ℕ} (h : k < n) : (2:ℝ)^k < 2^n :=
  pow_lt_pow_right₀ (by norm_num) h

theorem lower (n k : ℕ) (h : k < n) : (poly n).eval ((2:ℝ)^k) = 0 := by
  classical
  rw [poly,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
  simp

theorem diagonal (n : ℕ) : (poly n).eval ((2:ℝ)^n) = 1 := by
  classical
  rw [poly,eval_prod]
  apply Finset.prod_eq_one
  intro k hk
  have ne := (sub_pos.mpr (node_increase (Finset.mem_range.mp hk))).ne'
  simp [ne]

def node (j : ℕ) : ℝ := 2^j
def Q (n m : ℕ) : ℝ := ∑ j ∈ (poly n).support, |(poly n).coeff j| * (node j)^m
def dilation (n : ℕ) (r : ℝ) : ℝ := max 1 ((2:ℝ)^n*|r| *Q n n)
def coeff (n : ℕ) (r : ℝ) (j : ℕ) : ℝ := r / (dilation n r)^n * (poly n).coeff j
def scale (n : ℕ) (r : ℝ) (j : ℕ) : ℝ := dilation n r * node j
def moment (n : ℕ) (r : ℝ) (m : ℕ) : ℝ := ∑ j ∈ (poly n).support, coeff n r j * (scale n r j)^m
def rowAbs (n : ℕ) (r : ℝ) (m : ℕ) : ℝ := ∑ j ∈ (poly n).support, |coeff n r j| * (scale n r j)^m

theorem dilation_one (n : ℕ) (r : ℝ) : 1 ≤ dilation n r := le_max_left _ _
theorem scale_one (n : ℕ) (r : ℝ) (j : ℕ) : 1 ≤ scale n r j :=
  one_le_mul_of_one_le_of_one_le (dilation_one n r) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

private theorem evaluate (n m : ℕ) : ∑ j ∈ (poly n).support, (poly n).coeff j*(node j)^m =
    (poly n).eval ((2:ℝ)^m) := by
  rw [eval_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro j _
  simp only [node, ← pow_mul, Nat.mul_comm j m]

theorem moment_eq (n : ℕ) (r : ℝ) (m : ℕ) : moment n r m =
    (r/(dilation n r)^n*(dilation n r)^m)*(poly n).eval ((2:ℝ)^m) := by
  rw [← evaluate,Finset.mul_sum]
  unfold moment
  apply Finset.sum_congr rfl; intro j _
  unfold coeff scale; rw [mul_pow]; ring

theorem lower_moment (n : ℕ) (r : ℝ) {m : ℕ} (h : m < n) : moment n r m = 0 := by
  simp only [moment_eq,lower n m h,mul_zero]

theorem diagonal_moment (n : ℕ) (r : ℝ) : moment n r n = r := by
  have dp := (lt_of_lt_of_le zero_lt_one (dilation_one n r)).ne'
  rw [moment_eq,diagonal,mul_one,div_mul_cancel₀ _ (pow_ne_zero _ dp)]

theorem abs_bound (n : ℕ) (r : ℝ) {m : ℕ} (h : m < n) : rowAbs n r m ≤ (1/2:ℝ)^n := by
  let d := dilation n r
  have hd : 1 ≤ d := dilation_one n r
  have dp : 0 < d := zero_lt_one.trans_le hd
  have qm : Q n m ≤ Q n n := Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) h.le) (abs_nonneg _))
  have eq : rowAbs n r m = |r|/d^n*d^m*Q n m := by
    unfold rowAbs Q; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [d]; unfold coeff scale; rw [abs_mul,abs_div,mul_pow,abs_of_pos (pow_pos dp _)]
    ring
  have monotone : d^(m+1) ≤ d^n := pow_le_pow_right₀ hd h
  have ratio : d^m / d^n ≤ 1/d := by
    rw [div_le_div_iff₀ (pow_pos dp _) dp,one_mul,← pow_succ]
    exact monotone
  have q0 : 0 ≤ Q n n := Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (by unfold node; positivity))
  have wb : 2^n*|r| *Q n n ≤ d := le_max_right _ _
  calc
    _ = |r| *(d^m/d^n)*Q n m := by rw [eq]; ring
    _ ≤ |r| *(d^m/d^n)*Q n n := mul_le_mul_of_nonneg_left qm (by positivity)
    _ ≤ |r| *(1/d)*Q n n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (abs_nonneg _)) q0
    _ ≤ (1/2:ℝ)^n := by
      rw [div_pow,one_pow]
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ = (2^n*|r| *Q n n)/d := by ring
        _ ≤ 1 := (div_le_one dp).mpr wb

/-- The next finite correction matches the first outstanding moment. -/
def partialMoments : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, k => partialMoments n k + moment n ((-1:ℝ)^n-partialMoments n n) k
def residual (n : ℕ) := (-1:ℝ)^n-partialMoments n n

theorem hit (n : ℕ) : partialMoments (n+1) n = (-1:ℝ)^n := by
  rw [partialMoments,diagonal_moment]; ring

theorem sum_moments (m : ℕ) : ∑' n, moment n (residual n) m = (-1:ℝ)^m := by
  have h (l : ℕ) : ∑ n ∈ Finset.range l, moment n (residual n) m = partialMoments l m := by
    induction l with
    | zero => simp [partialMoments]
    | succ l ih => rw [Finset.sum_range_succ,ih,partialMoments,residual]
  have off (n : ℕ) (hn : n ∉ Finset.range (m+1)) : moment n (residual n) m = 0 :=
    lower_moment _ _ (by simpa using hn)
  rw [tsum_eq_sum off,h,hit]

theorem absolute_moments (m : ℕ) : Summable (fun n => rowAbs n (residual n) m) := by
  have geo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  apply (summable_nat_add_iff (m+1)).mp
  apply ((summable_nat_add_iff (m+1)).mpr geo).of_nonneg_of_le
  · intro n
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans (scale_one _ _ _)) _))
  · intro n; exact abs_bound _ _ (by omega)

#print axioms sum_moments
#print axioms absolute_moments
end
end Schlafli.SeeleyMoments


