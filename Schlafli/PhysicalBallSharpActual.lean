import Schlafli.PhysicalBallInverse
import Schlafli.DifferentiatedGalerkinActualNorm

namespace Schlafli.PhysicalBallSharpActual
open Set PhysicalGalerkin SmoothGalerkinLimitPDE PhysicalBallInverse TorusCauchyRightInverse
open DifferentiatedGalerkinActualNorm DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinLimit
open DifferentiatedGalerkinData DifferentiatedGalerkinTimeIntegral GlobalPeriodicBounds
noncomputable section

/-- For the very same ball solution, the high-order terms may be chosen to be the
actual, time-integrated squared norms of the input, with just three finite
low-order constants from its smooth periodic extension. -/
theorem actual {M G H : ℝ} (E : Extension) (V : Comps → UnitSlab) (h : Sharp M G H E V) :
    ∃ low p₃ f₃ : ℝ, ∀ d i t, t∈Icc (0:ℝ) 1 →
      Summable (smass (d+1) (slice (by norm_num) (V i) t)) ∧
      (81/1600:ℝ)*normSq (d+1) (slice (by norm_num) (V i) t) ≤
      integralBound 0 1 (81/1600) M G H low p₃ f₃ d
        (fun r => channelSq (d+1) (first (by norm_num) (A E) r) (lower (by norm_num) (B E) r))
        (fun r => sourceSq (d+1) (src (by norm_num) (f E) r)) t := by
  have h01 : (0:ℝ)≤1 := by norm_num
  obtain ⟨P,F,data⟩ := at_order 0 1 h01 E.principal E.lower E.forcing
  refine ⟨coefficientBound 1 (P 4),matrixSup 3 (P 3),forcingSup 3 (F 3),?_⟩
  intro d i t ht
  obtain ⟨cc,cf,small,third⟩ := actual_inputs (d+1) (first h01 (A E)) (lower h01 (B E)) (src h01 (f E))
    (fun j p l => (sliceC h01 _).continuousOn) (fun p l => (sliceC h01 _).continuousOn)
    (fun p => (sliceC h01 _).continuousOn) P F (fun m _ => data m)
  exact h d _ _ _ _ _ cc cf (sq_nonneg _) small third (fun r hr => own_spectrum (data _ r hr)) i t ht

#print axioms actual
end
end Schlafli.PhysicalBallSharpActual