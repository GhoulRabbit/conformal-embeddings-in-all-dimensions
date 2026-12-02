import Schlafli.RealCauchyRightInverse
import Schlafli.NewtonGuardedComposition

namespace Schlafli.GeometricForcingCoefficients
open Set RealCauchyRightInverse MovingEvolution ThreeMovingPencil ThreeMovingGeometry
open scoped BigOperators ContDiff
noncomputable section

def offCoefficient (z : Jet) (a : ℝ) (i p : Fin 3) : ℝ :=
  safeInv (ThreeMovingPencil.time z) i p / a

def diagCoefficient (z : Jet) (a : ℝ) (i p k : Fin 3) : ℝ :=
  -(safeInv (ThreeMovingPencil.time z) i p * mix z p (.inr k)) / a

/-- The true normalized forcing with its conformal denominator split into
a fixed finite sum of geometric coefficients times raw error entries. -/
theorem expand (z : Jet) (a : ℝ) (e : J3) (i : Fin 3) :
    source z (fun p q => e p q / (2*a)) i =
      ∑ p, (offCoefficient z a i p * e (leftIndex p) (rightIndex p) +
             ∑ k, diagCoefficient z a i p k * e k k) := by
  unfold source MovingEvolution.force
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    Fintype.sum_sum_type,stack,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,zero_add,Pi.neg_apply,diag3,normalOff]
  apply Finset.sum_congr rfl
  intro p _
  unfold offCoefficient diagCoefficient
  simp only [div_eq_mul_inv,mul_inv_rev,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro k _; ring

#print axioms expand
end
end Schlafli.GeometricForcingCoefficients
