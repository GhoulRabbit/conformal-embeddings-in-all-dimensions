import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One radial choice of truncation for all derivatives. The solution grows by
at most one extra power, while the defect decreases faster than every power.
The estimates allow arbitrary constants at every finite truncation. -/
namespace Conformal49.DiagonalTruncation
open Set Filter
noncomputable section

private def row (A : ℕ → ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), max 0 (A n j)

private def threshold (A B : ℕ → ℕ → ℝ) (n : ℕ) := (n:ℝ) + 1 + row A n + row B n

private theorem row_nonneg (A : ℕ → ℕ → ℝ) (n : ℕ) : 0 ≤ row A n :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

private theorem row_large (A : ℕ → ℕ → ℝ) {n s : ℕ} (hs : s ≤ n) : A n s ≤ row A n := by
  apply (le_max_right 0 _).trans
  exact Finset.single_le_sum (fun i _ => le_max_left 0 (A n i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))

private def depth (A B : ℕ → ℕ → ℝ) (r : ℝ) := Nat.findGreatest (fun n => threshold A B n ≤ r) ⌊r⌋₊

private theorem reaches (A B : ℕ → ℕ → ℝ) {k : ℕ} {r : ℝ} (h : threshold A B k ≤ r) :
    k ≤ depth A B r ∧ threshold A B (depth A B r) ≤ r := by
  have nat : (k:ℝ) ≤ r := by dsimp [threshold] at h; linarith [row_nonneg A k,row_nonneg B k]
  exact ⟨Nat.le_findGreatest (Nat.le_floor nat) h,
    Nat.findGreatest_spec (P := fun j => threshold A B j ≤ r) (Nat.le_floor nat) h⟩

private theorem bounded_row (A B H : ℕ → ℕ → ℝ) (s : ℕ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ≤ R, H (depth A B r) s ≤ M := by
  let M := ∑ j ∈ Finset.range (⌊R⌋₊+1), max 0 (H j s)
  refine ⟨M,Finset.sum_nonneg (fun _ _ => le_max_left _ _),?_⟩
  intro r hr
  have lim : depth A B r ≤ ⌊R⌋₊ := (Nat.findGreatest_le _).trans (Nat.floor_mono hr)
  exact (le_max_right 0 _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (H i s))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le lim)))

theorem choose_depth (A B : ℕ → ℕ → ℝ) :
    ∃ N : ℝ → ℕ, (∀ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, A (N r) s * r^s ≤ C * r^(s+1)) ∧
      ∀ s d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, B (N r) s * r^s / r^(N r+1) ≤ C / r^d := by
  let N := depth A B
  refine ⟨N,?_,?_⟩
  · intro s
    let R := threshold A B s
    obtain ⟨M,nn,small⟩ := bounded_row A B A s R
    refine ⟨max 1 M,by positivity,?_⟩
    intro r hr
    have c : A (N r) s ≤ max 1 M * r := by
      by_cases h : R ≤ r
      · obtain ⟨sk,ok⟩ := reaches A B h
        change s ≤ N r at sk
        change threshold A B (N r) ≤ r at ok
        have ar := row_large A sk
        dsimp only [threshold] at ok
        exact (ar.trans (by linarith [row_nonneg B (N r),Nat.cast_nonneg (α := ℝ) (N r)] : row A (N r) ≤ r)).trans
          (le_mul_of_one_le_left (by linarith) (le_max_left _ _))
      · exact (small r (le_of_not_ge h)).trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hr))
    calc
      _ ≤ (max 1 M * r) * r^s := mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by rw [pow_succ]; ring
  · intro s d
    let R := threshold A B (s+d)
    have rpos : 1 ≤ R := by dsimp [R,threshold]; linarith [row_nonneg A (s+d),row_nonneg B (s+d),Nat.cast_nonneg (α := ℝ) (s+d)]
    obtain ⟨M,nn,small⟩ := bounded_row A B B s R
    let C := max 1 (M * R^(s+d))
    have cn : 1 ≤ C := le_max_left _ _
    refine ⟨C,by linarith,?_⟩
    intro r hr
    have rp : 0 < r := by linarith
    rw [div_le_div_iff₀ (pow_pos rp _) (pow_pos rp _)]
    rw [mul_assoc,← pow_add]
    by_cases h : R ≤ r
    · obtain ⟨sk,ok⟩ := reaches A B h
      change s+d ≤ N r at sk
      change threshold A B (N r) ≤ r at ok
      have br := row_large B (show s ≤ N r by omega)
      dsimp only [threshold] at ok
      have b : B (N r) s ≤ r := br.trans (by linarith [row_nonneg A (N r),Nat.cast_nonneg (α := ℝ) (N r)])
      calc
        _ ≤ r * r^(s+d) := mul_le_mul_of_nonneg_right b (by positivity)
        _ = r^(s+d+1) := (pow_succ' ..).symm
        _ ≤ r^(N r+1) := pow_le_pow_right₀ hr (by omega)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) cn
    · have lo := le_of_not_ge h
      calc
        _ ≤ M * R^(s+d) := mul_le_mul (small r lo) (pow_le_pow_left₀ rp.le lo _) (by positivity) nn
        _ ≤ C := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr)

end
end Conformal49.DiagonalTruncation
