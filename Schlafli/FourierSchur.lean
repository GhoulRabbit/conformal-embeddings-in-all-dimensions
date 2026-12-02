import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Schlafli.FourierSchur

private theorem weighted_square {I : Type*} (s : Finset I) (w u : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * u i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (u i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * u i)
  simpa only [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow, Real.sq_sqrt (hw _)] using h

private theorem reindexed_mass {G : Type*} [AddCommGroup G] (w : G → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (s : Finset G)
    (f : G → G) (hf : Function.Injective f) :
    ∑ j ∈ s, w (f j) ≤ ∑' j, w j := by
  classical
  rw [← Finset.sum_image (f := w) (g := f) hf.injOn]
  exact hs.sum_le_tsum _ (fun j _ => hw j)

/-- Rectangular truncations on any abelian frequency group. In particular,
for the two-torus use G = Int × Int, with ordinary lattice subtraction.
Input and output cutoffs are independent and never enter the norm bound. -/
theorem truncated_l2 {G 𝕜 E F : Type*} [AddCommGroup G] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S T : Finset G) (w : G → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : Summable w)
    (K : G → G → E →L[𝕜] F) (hK : ∀ n ∈ T, ∀ k ∈ S, ‖K n k‖ ≤ w (n-k))
    (u : G → E) :
    ∑ n ∈ T, ‖∑ k ∈ S, K n k (u k)‖^2 ≤ (∑' j, w j)^2 * ∑ k ∈ S, ‖u k‖^2 := by
  classical
  let M := ∑' j, w j
  have hM : 0 ≤ M := tsum_nonneg hw
  have row (n : G) : ∑ k ∈ S, w (n-k) ≤ M :=
    reindexed_mass w hw hs S (fun k => n-k) (fun _ _ h => sub_right_inj.mp h)
  have col (k : G) : ∑ n ∈ T, w (n-k) ≤ M :=
    reindexed_mass w hw hs T (fun n => n-k) (fun _ _ h => sub_left_inj.mp h)
  have step (n : G) (hn : n ∈ T) :
      ‖∑ k ∈ S, K n k (u k)‖^2 ≤ M * ∑ k ∈ S, w (n-k)*‖u k‖^2 := by
    have h₁ : ‖∑ k ∈ S, K n k (u k)‖ ≤ ∑ k ∈ S, w (n-k)*‖u k‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      exact ((K n k).le_opNorm (u k)).trans (mul_le_mul_of_nonneg_right (hK n hn k hk) (norm_nonneg _))
    calc
      _ ≤ (∑ k ∈ S, w (n-k)*‖u k‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      _ ≤ (∑ k ∈ S, w (n-k)) * ∑ k ∈ S, w (n-k)*‖u k‖^2 :=
        weighted_square S (fun k => w (n-k)) (fun k => ‖u k‖) (fun k => hw _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (row n)
        (Finset.sum_nonneg (fun k _ => mul_nonneg (hw _) (sq_nonneg _)))
  calc
    _ ≤ ∑ n ∈ T, M * ∑ k ∈ S, w (n-k)*‖u k‖^2 := Finset.sum_le_sum step
    _ = M * ∑ k ∈ S, (∑ n ∈ T, w (n-k))*‖u k‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ M * ∑ k ∈ S, M*‖u k‖^2 := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply Finset.sum_le_sum; intro k _
      exact mul_le_mul_of_nonneg_right (col k) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← pow_two]

/-- Exact ordinary lattice decay in the maximum norm, with the origin included. -/
noncomputable def latticeWeight (d : ℕ) (m : ℤ × ℤ) : ℝ :=
  1 / (1 + (max m.1.natAbs m.2.natAbs : ℕ))^d

theorem latticeWeight_nonneg (d : ℕ) (m : ℤ × ℤ) : 0 ≤ latticeWeight d m := by
  unfold latticeWeight; positivity

private theorem cube_summable : Summable (latticeWeight 3) := by
  classical
  rw [summable_partition (latticeWeight_nonneg 3) Int.existsUnique_mem_box]
  refine ⟨fun n => (hasSum_fintype (β := Finset.box (α := ℤ × ℤ) n) _).summable, ?_⟩
  suffices hs : Summable fun n : ℕ =>
      ∑' (_ : Finset.box (α := ℤ × ℤ) n), 1 / (1+(n:ℝ))^3 by
    exact hs.congr fun n => tsum_congr fun p => by simp [latticeWeight,Int.mem_box.mp p.2]
  simp only [tsum_fintype, Finset.univ_eq_attach, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 8).of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Int.card_box hn.ne', Nat.cast_mul, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity)]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ) * (1/(1+(n:ℝ))^3) ≤ 1 / (n:ℝ)^2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n:ℝ)]
  calc
    _ = 8*((n:ℝ)*(1/(1+(n:ℝ))^3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem latticeWeight_summable {d : ℕ} (hd : 3 ≤ d) : Summable (latticeWeight d) := by
  apply cube_summable.of_nonneg_of_le (latticeWeight_nonneg d)
  intro m
  unfold latticeWeight
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hd

/-- The actual polynomial-decay kernel bound on two-dimensional Fourier frequencies.
The scalar constant is independent of both truncations and the vector dimensions. -/
theorem polynomial_lattice_l2 {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hc : 0 ≤ C) (S T : Finset (ℤ × ℤ))
    (K : (ℤ × ℤ) → (ℤ × ℤ) → E →L[𝕜] F)
    (hK : ∀ n ∈ T, ∀ k ∈ S, ‖K n k‖ ≤ C*latticeWeight d (n-k)) (u : (ℤ × ℤ) → E) :
    ∑ n ∈ T, ‖∑ k ∈ S, K n k (u k)‖^2 ≤
      (C * ∑' j, latticeWeight d j)^2 * ∑ k ∈ S, ‖u k‖^2 := by
  simpa only [tsum_mul_left] using truncated_l2 S T (fun j => C*latticeWeight d j)
    (fun j => mul_nonneg hc (latticeWeight_nonneg d j)) ((latticeWeight_summable hd).mul_left C) K hK u

#print axioms latticeWeight_summable
#print axioms polynomial_lattice_l2
#print axioms truncated_l2
end Schlafli.FourierSchur
