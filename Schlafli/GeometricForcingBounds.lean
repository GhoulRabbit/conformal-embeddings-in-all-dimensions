import Schlafli.GeometricForcingCoefficients
import Schlafli.NewtonSourceProducts

namespace Schlafli.GeometricForcingBounds
open Set NewtonSourceProducts GeometricForcingCoefficients RealCauchyRightInverse MovingEvolution
open ThreeMovingPencil ThreeMovingGeometry
open scoped ContDiff BigOperators
noncomputable section

variable {X N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Set X} {T h : N → ℝ} {k : ℕ}

private theorem sum_three {f : Fin 3 → N → X → ℝ} (op : IsOpen D)
    (hf : ∀ l, Bounds T h D k (f l)) : Bounds T h D k (fun n x => ∑ l, f l n x) := by
  simpa only [Fin.sum_univ_three,add_assoc] using ((hf 0).add op ((hf 1).add op (hf 2)))

/-- Every derivative of the true forcing contains a factor of the measured
error or one of its derivatives. The coefficient constants are independent
of the error amplitude, for all stages and all coordinates. -/
theorem forcing (op : IsOpen D) (ht : ∀ n,0≤T n) (hh : ∀ n,0≤h n)
    (z : N → X → Jet) (a : N → X → ℝ) (e : N → X → J3)
    (off : ∀ i p, Bounds T (fun _=>1) D k (fun n x => offCoefficient (z n x) (a n x) i p))
    (diag : ∀ i p l, Bounds T (fun _=>1) D k (fun n x => diagCoefficient (z n x) (a n x) i p l))
    (error : ∀ p q, Bounds T h D k (fun n x => e n x p q)) (i : Fin 3) :
    Bounds T h D k (fun n x => source (z n x) (fun p q => e n x p q/(2*a n x)) i) := by
  simp_rw [GeometricForcingCoefficients.expand]
  apply sum_three op
  intro p
  apply Bounds.add op
  · exact (off i p).mul op ht hh (error _ _)
  · exact sum_three op (fun l => (diag i p l).mul op ht hh (error l l))

#print axioms forcing
end
end Schlafli.GeometricForcingBounds
