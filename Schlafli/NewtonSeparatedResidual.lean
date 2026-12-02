import Schlafli.NewtonResidualScale

namespace Schlafli.NewtonResidualScale
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds NewtonPointwise NewtonResidualDerivatives
noncomputable section

/-- The leading coefficient is uniform in the requested tail order. -/
theorem separated {I : Type*} (T prev : I → ℝ) (E : I → Field) (loss : ℕ)
    (ht : ∀ i, 1 ≤ T i) (hp : ∀ i, 1 ≤ prev i) (next : ∀ i,(T i)^2=(prev i)^3)
    (reg : ∀ i j, Summable (mass j (coeff (E i))))
    (high : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ i, normAt (3+k) (E i) ≤ A*(prev i)^(k+loss))
    (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (read (E i)) x‖ ≤ B*(T i)^j*normAt 3 (E i)+D/(T i)^m := by
  let B := ‖omega‖^j*embeddingConstant
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨B,hB,fun m => ?_⟩
  obtain ⟨K,hK,q⟩ := NewtonResidualInterpolation.intermediate T prev E 3 j (j+loss) ht
    (fun i => zero_le_one.trans (hp i)) next reg
    (fun l => by
      obtain ⟨A,hA,u⟩ := high (j+l)
      exact ⟨A,hA,fun i => by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using u i⟩) m
  refine ⟨B*K,mul_nonneg hB hK,fun i x => ?_⟩
  have point := full (E i) (reg i) j x
  rw [Nat.add_comm j 3] at point
  exact point.trans ((mul_le_mul_of_nonneg_left (q i) hB).trans_eq (by ring))

#print axioms separated
end
end Schlafli.NewtonResidualScale
