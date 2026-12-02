import Schlafli.NewtonFullField
import Schlafli.ConcreteNewtonStageTails
import Schlafli.NewtonSeparatedResidual

namespace Schlafli.NewtonCorrectionFrequencies
open NewtonPhysicalBounds NewtonPointwise NewtonTorusSmoothing NewtonFourierTail ConcreteNewtonStage
noncomputable section

theorem tail_reg (t : ℝ) (ht : 1 ≤ t) (f : Field) (reg : ∀ j, Summable (mass j (coeff f))) :
    ∀ j, Summable (mass j (coeff (f - smooth t f))) := by
  intro j
  rw [coeff_tail]
  exact (high_decay t (zero_lt_one.trans_le ht) j 0 _ (by simpa using reg j)).1

/-- Arbitrarily rapid decay of the unretained physical correction, on all points.
The high constants may grow with the derivative order but the fixed loss never does. -/
theorem discarded {I : Type*} (t p : I → ℝ) (f : I → Field) (a : ℕ)
    (ht : ∀ i,1 ≤ t i) (hp : ∀ i,0 ≤ p i) (adj : ∀ i,(t i)^2=(p i)^3)
    (reg : ∀ i j, Summable (mass j (coeff (f i))))
    (high : ∀ j, ∃ C : ℝ,0 ≤ C ∧ ∀ i,normAt j (f i) ≤ C*(p i)^(j+a))
    (j m : ℕ) : ∃ K : ℝ,0 ≤ K ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (NewtonFullField.liftedReal (f i-smooth (t i) (f i))) x‖ ≤ K/(t i)^m := by
  let l := 3*m+2*(j+3+a)
  obtain ⟨C,hC,bd⟩ := high (j+3+l)
  let B := ‖omega‖^j*embeddingConstant
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨B*C,mul_nonneg hB hC,fun i x => ?_⟩
  have hi : normAt (j+3+l) (f i) ≤ C*(p i)^(l+(j+3+a)) := by
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using bd i
  have ts := single_tail (hp i) (ht i) (adj i) (j+3) (j+3+a) l m le_rfl _ hC (reg i _) hi
  have pts := NewtonFullField.real_bound _ (tail_reg _ (ht i) _ (reg i)) j x
  rw [← mul_assoc] at pts
  exact pts.trans ((mul_le_mul_of_nonneg_left ts hB).trans_eq (by ring))

/-- The leading residual multiplier survives every requested tail order. -/
theorem retained {I : Type*} (t e : I → ℝ) (f : I → Field) (q : ℕ) {A : ℝ}
    (ht : ∀ i, 1 ≤ t i) (hA : 0 ≤ A)
    (low : ∀ m : ℕ, ∃ D : ℝ,0 ≤ D ∧ ∀ i, normAt 0 (smooth (t i) (f i)) ≤ A*(t i)^q*e i+D/(t i)^m)
    (j : ℕ) : ∃ B : ℝ,0 ≤ B ∧ ∀ m : ℕ, ∃ K : ℝ,0 ≤ K ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (realLift (t i) (f i)) x‖ ≤ B*(t i)^(q+j+3)*e i+K/(t i)^m := by
  let R := 125*‖omega‖^j
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨R*A,mul_nonneg hR hA,fun m => ?_⟩
  obtain ⟨D,hD,h⟩ := low (m+(j+3))
  refine ⟨R*D,mul_nonneg hR hD,fun i x => ?_⟩
  have pos := zero_lt_one.trans_le (ht i)
  refine (real_bernstein j _ (ht i) _ x).trans ((mul_le_mul_of_nonneg_left (h i)
    (mul_nonneg hR (pow_nonneg pos.le _))).trans_eq ?_)
  change R*(t i)^(j+3)*(A*(t i)^q*e i+D/(t i)^(m+(j+3))) = _
  simp only [pow_add]
  field_simp [pos.ne'] <;> ring

#print axioms discarded
#print axioms retained
end
end Schlafli.NewtonCorrectionFrequencies
