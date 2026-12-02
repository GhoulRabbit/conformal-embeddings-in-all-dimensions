import Conformal49.VolterraEquation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Quantitative inverse bounds for the actual Volterra operator and solutions,
uniform on bounded sets of coefficient paths in an arbitrary real Banach space. -/
namespace Conformal49.VolterraNorms
open Set Filter VolterraEquation TimeIntegration
open scoped Topology ContDiff
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def resolvent (A : Paths (End V)) : End (Paths V) := Ring.inverse (1-op A)

theorem norm_resolvent (A : Paths (End V)) : ‖resolvent A‖ ≤ Real.exp ‖A‖ := by
  let L := op A
  have fact := Real.summable_pow_div_factorial ‖A‖
  have normSum : Summable fun n : ℕ => ‖L^n‖ :=
    fact.of_nonneg_of_le (fun _ => norm_nonneg _) (power_norm A)
  have sm : Summable fun n : ℕ => L^n := normSum.of_norm
  let S := ∑' n : ℕ, L^n
  have next := sm.tsum_eq_zero_add
  have id : (1-L)*S = 1 := by
    rw [sub_mul,one_mul,sub_eq_iff_eq_add]
    dsimp only [S]
    rw [← sm.tsum_mul_left L]
    simpa only [pow_zero,← pow_succ'] using next
  have eqn : resolvent A = S := by
    change Ring.inverse (1-L) = S
    calc
      _ = Ring.inverse (1-L)*((1-L)*S) := by rw [id,mul_one]
      _ = S := Ring.inverse_mul_cancel_left (1-L) S (invertible A)
  rw [eqn]
  apply (norm_tsum_le_tsum_norm normSum).trans
  apply (normSum.tsum_le_tsum (power_norm A) fact).trans_eq
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem norm_solve (A : Paths (End V)) (v : Paths V) :
    ‖solve A v‖ ≤ Real.exp ‖A‖ * ‖v‖ :=
  ((resolvent A).le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_resolvent A) (norm_nonneg _))

def linearOp : Paths (End V) →L[ℝ] End (Paths V) :=
  ((ContinuousLinearMap.compL ℝ (Paths V) (Paths V) (Paths V)) integralOp).comp
    (PathComposition.applyFields (K := Time) (E := V) (F := V))

theorem linearOp_bound (A : Paths (End V)) : ‖linearOp A‖ ≤ ‖A‖ := by
  change ‖op A‖ ≤ ‖A‖
  simpa only [pow_one,Nat.factorial_one,Nat.cast_one,div_one] using power_norm A 1

end
end Conformal49.VolterraNorms
