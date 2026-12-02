import Schlafli.SeeleyFourierField

namespace Schlafli.SeeleyNewtonTorus
open Set SeeleyCube NewtonTorusSmoothing NewtonFourierTail
open scoped ContDiff
noncomputable section

/-- Any globally smooth representative agreeing on precisely the fixed
closed cube yields the same field as the total matrix-data extension. -/
theorem extendData_eq (v : ConcreteNewtonStage.Data) (i j : Fin 3) (f : P → ℝ)
    (hf : ContDiff ℝ ∞ f) (h : EqOn (v i j) f domain) :
    extendData v i j = field (fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp hf.continuous) := by
  classical
  have hv : ContinuousOn (v i j) domain := hf.continuous.continuousOn.congr h
  rw [extendData,dif_pos hv]; apply ContinuousMap.coe_injective
  rw [completed_eq]
  exact periodize_dependsOnly (fun x hx => congrArg Complex.ofReal (h hx))

theorem extendData_energy (v : ConcreteNewtonStage.Data) (i j : Fin 3) (f : P → ℝ)
    (hf : ContDiff ℝ ∞ f) (h : EqOn (v i j) f domain) (k : ℕ) :
    Summable (mass k (coeff (extendData v i j))) := by
  rw [extendData_eq v i j f hf h]
  exact energy_field _ (Complex.ofRealCLM.contDiff.comp hf) k

#print axioms extendData_energy
end
end Schlafli.SeeleyNewtonTorus
