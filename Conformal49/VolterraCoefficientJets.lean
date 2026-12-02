import Conformal49.InverseJetBounds
import Conformal49.VolterraNorms
import Conformal49.LinearFlowStrip

/-! All derivatives of the Volterra resolvent with respect to the entire
coefficient path are uniformly bounded when its supremum norm is bounded.
The coefficient may vary in infinitely many ways and need not be small. -/
namespace Conformal49.VolterraCoefficientJets
open Set Filter VolterraEquation TimeIntegration VolterraNorms VolterraSegments
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem op_value (A : Paths (End V)) : linearOp A = op A := rfl

private theorem formula (A : Paths (End V)) : resolvent A = Ring.inverse (1-op A) := rfl

private theorem raw_jets (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Paths (End V),
    ‖iteratedFDeriv ℝ n (resolvent (V := V)) A‖ ≤ C*‖resolvent A‖^(n+1) := by
  apply InverseJetBounds.named_resolvent (X := Paths (End V)) (R := End (Paths V))
    (op (V := V)) (resolvent (V := V)) (linearOp (V := V))
  · exact linearOp_bound
  · exact op_value
  · exact formula
  · exact invertible

theorem resolvent_jets (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Paths (End V),
    ‖iteratedFDeriv ℝ n VolterraNorms.resolvent A‖ ≤ C * (Real.exp ‖A‖)^(n+1) := by
  obtain ⟨C,nn,est⟩ := raw_jets (V := V) n
  refine ⟨C,nn,fun A => (est A).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_resolvent A) _) nn

private theorem real_scale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : ℝ) (y : Y) (M : ℝ) (h : ‖y‖ ≤ M) : ‖t • y‖ ≤ |t| * M := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg t)

theorem endpoint_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : ℝ × P → End V} {T : ℝ} {B : Set P} (sA : ContinuousOn A (domain T B))
    (v : P → V) {z : ℝ × P} (hz : z ∈ domain T B) {M : ℝ} (hm : 0 ≤ M)
    (along : ∀ a : Time, ‖A ((a:ℝ)*z.1,z.2)‖ ≤ M) :
    ‖LinearFlowStrip.endpoint A v z‖ ≤ Real.exp (|z.1| * M) * ‖v z.2‖ := by
  have coef : ‖LinearFlowStrip.coeff A z‖ ≤ |z.1| * M := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) hm)).mpr
    intro a
    change ‖z.1 • samples A z a‖ ≤ _
    rw [samples_apply sA hz]
    exact real_scale (Y := End V) z.1 _ M (along a)
  have init : ‖constantPath (v z.2)‖ ≤ ‖v z.2‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  have raw := norm_solve (LinearFlowStrip.coeff A z) (constantPath (v z.2))
  apply ((LinearFlowStrip.trajectory A v z).norm_coe_le_norm oneTime).trans (raw.trans ?_)
  exact mul_le_mul (Real.exp_le_exp.mpr coef) init (norm_nonneg _) (Real.exp_pos _).le

end
end Conformal49.VolterraCoefficientJets
