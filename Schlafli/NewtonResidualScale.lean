import Schlafli.NewtonResidualDerivatives

namespace Schlafli.NewtonResidualScale
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds NewtonPointwise NewtonResidualDerivatives
noncomputable section

/-- Under only the coarse high-order growth inherited from the preceding
cutoff, the physical derivatives of the actual residual may be measured with
any prescribed small tail T^(-m) and a low Fourier norm. The derivative order
costs exactly one current-cutoff power per physical coordinate derivative. -/
theorem actual {I : Type*} (T prev : I → ℝ) (E : I → Field) (loss : ℕ)
    (ht : ∀ i, 1 ≤ T i) (hp : ∀ i, 1 ≤ prev i) (next : ∀ i,(T i)^2=(prev i)^3)
    (reg : ∀ i j, Summable (mass j (coeff (E i))))
    (high : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ i, normAt (3+k) (E i) ≤ A*(prev i)^(k+loss))
    (m j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (read (E i)) x‖ ≤ C*((T i)^j*normAt 3 (E i)+1/(T i)^m) := by
  have step := NewtonResidualInterpolation.intermediate T prev E 3 j (j+loss) ht
    (fun i => zero_le_one.trans (hp i)) next reg
    (fun l => by
      obtain ⟨A,hA,u⟩ := high (j+l)
      exact ⟨A,hA,fun i => by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using u i⟩) m
  obtain ⟨K,hK,q⟩ := step
  let B := ‖omega‖^j*embeddingConstant
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨B*(1+K),mul_nonneg hB (by linarith),fun i x => ?_⟩
  let A := (T i)^j*normAt 3 (E i)
  let tail := 1/(T i)^m
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (zero_le_one.trans (ht i)) _) (Real.sqrt_nonneg _)
  have htail : 0 ≤ tail := div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans (ht i)) _)
  have hfull := full (E i) (reg i) j x
  rw [Nat.add_comm j 3] at hfull
  refine hfull.trans ((mul_le_mul_of_nonneg_left (q i) hB).trans ?_)
  change B*(A+K/(T i)^m) ≤ B*(1+K)*(A+tail)
  rw [show K/(T i)^m=K*tail by dsimp [tail];ring, mul_assoc B (1+K) (A+tail)]
  apply mul_le_mul_of_nonneg_left _ hB
  nlinarith [mul_nonneg hK hA]

/-- A fixed number of low derivatives stays small simultaneously, at a single
fixed polynomial cost. Higher derivatives can independently use the preceding
coarse growth when proving rapid tails. -/
theorem low {I : Type*} (T prev : I → ℝ) (E : I → Field) (loss : ℕ)
    (ht : ∀ i, 1 ≤ T i) (hp : ∀ i, 1 ≤ prev i) (next : ∀ i,(T i)^2=(prev i)^3)
    (reg : ∀ i j, Summable (mass j (coeff (E i))))
    (high : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ i, normAt (3+k) (E i) ≤ A*(prev i)^(k+loss))
    (m d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ d, ∀ i x,
      ‖iteratedFDeriv ℝ j (read (E i)) x‖ ≤ C*((T i)^d*normAt 3 (E i)+1/(T i)^m) := by
  choose A hA step using actual T prev E loss ht hp next reg high m
  let C := ∑ j ∈ Finset.range (d+1), A j
  refine ⟨C,Finset.sum_nonneg fun j _ => hA j,fun j hj i x => ?_⟩
  have top : A j ≤ C := Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hpow := pow_le_pow_right₀ (ht i) hj
  have pos : 0 ≤ T i := zero_le_one.trans (ht i)
  apply (step j i x).trans
  exact mul_le_mul top (add_le_add_right (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)) _)
    (add_nonneg (mul_nonneg (pow_nonneg pos _) (Real.sqrt_nonneg _)) (div_nonneg zero_le_one (pow_nonneg pos _)))
    (Finset.sum_nonneg fun k _ => hA k)

#print axioms actual
#print axioms low
end
end Schlafli.NewtonResidualScale
