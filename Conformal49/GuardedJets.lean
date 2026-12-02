import Conformal49.PhysicalJetBounds
import Conformal49.GuardedComposition

/-! A finite derivative budget with an indicated number of uniformly bounded
low derivatives. The smoothing frequency is shared by all orders. -/
namespace Conformal49.GuardedJets
open Set PhysicalJetBounds
noncomputable section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def On (U : Set X) (f : X → Y) (d n : ℕ) (P M : ℝ) : Prop :=
  ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k f x‖ ≤ M*P^(k-d)

theorem plain {U : Set X} {f : X → Y} {d n : ℕ} {P M : ℝ} (h : On U f d n P M)
    (p1 : 1 ≤ P) (mn : 0 ≤ M) {j : ℕ} (hj : j ≤ n) : JetsOn U f j (M*P^(j-d)) :=
  fun k hk x hx => (h k (hk.trans hj) x hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 (Nat.sub_le_sub_right hk _)) mn)

theorem one {U : Set X} {f : X → Y} {d n : ℕ} {M : ℝ} :
    On U f d n 1 M ↔ JetsOn U f n M := by simp only [On,JetsOn,one_pow,mul_one]

theorem mono_bound {U : Set X} {f : X → Y} {d n : ℕ} {P M N : ℝ} (h : On U f d n P M)
    (p1 : 1 ≤ P) (le : M ≤ N) : On U f d n P N := fun k hk x hx =>
  (h k hk x hx).trans (mul_le_mul_of_nonneg_right le (pow_nonneg (zero_le_one.trans p1) _))

end
end Conformal49.GuardedJets
