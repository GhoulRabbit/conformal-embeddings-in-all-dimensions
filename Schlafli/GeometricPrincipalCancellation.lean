import Schlafli.GeometricFourierPencil
import Schlafli.PhysicalGeneratorBridge
namespace Schlafli.GeometricFourierPencil
open PhysicalCoefficientBridge UnitAddTorus MeasureTheory FourierCoupling PrincipalBridge
open ThreeMovingPencil ThreeMovingGeometry SpatialAdjoint
noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 1300000 in
private theorem interaction_bound (A : Channel → Operator) (c : Channel) (k : Freq) :
    ‖interaction A c k‖ ≤ |freq c.1 k| * (‖A c‖+‖adjCoeff A c‖) := by
  apply (interaction A c k).opNorm_le_bound (mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  intro B
  change ‖freq c.1 k • (B.comp (A c) - (adjCoeff A c).comp B)‖ ≤ _
  have hn (z : ℂ) (Q : Operator) : ‖z • Q‖ = ‖z‖ * ‖Q‖ := norm_smul z Q
  rw [real_action, hn, Complex.norm_real, Real.norm_eq_abs]
  have upper := (norm_sub_le _ _).trans (add_le_add (B.opNorm_comp_le (A c))
    ((adjCoeff A c).opNorm_comp_le B))
  exact (mul_le_mul_of_nonneg_left upper (abs_nonneg _)).trans_eq (by ring)

theorem interaction_summable (A : Channel → Operator) {C : ℝ}
    (dec : ∀ j b, ‖A (j,b)‖ ≤ C*FourierSchur.latticeWeight 4 b) (k : Freq) :
    Summable (fun c => ‖interaction A c k‖) := by
  apply (summable_prod_of_nonneg (fun c => norm_nonneg (interaction A c k))).2
  refine ⟨fun j => ?_, (hasSum_fintype _).summable⟩
  apply ((FourierSchur.latticeWeight_summable (by decide : 3 ≤ 4)).mul_left (2*C*|freq j k|)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro b
  have adj : ‖adjCoeff A (j,b)‖ ≤ C*FourierSchur.latticeWeight 4 b := by
    simpa only [adjCoeff,LinearIsometryEquiv.norm_map,FourierSchur.latticeWeight,Prod.fst_neg,
      Prod.snd_neg,Int.natAbs_neg] using dec j (-b)
  exact (interaction_bound A (j,b) k).trans ((mul_le_mul_of_nonneg_left (add_le_add (dec j b) adj)
    (abs_nonneg (freq j k))).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
/-- Vanishing of the entire leading convolution for the actual geometric
symmetrizer. The spatial Fourier series and both adjoint interactions are
derived from the physical coefficient integrals and an order-four decay bound. -/
theorem cancel (A : Fin 2 → Torus → ThreePolynomialEnergy.Mat)
    (fcont : ∀ j, Continuous (coefficientField A j)) (hcont : ∀ k, Continuous (energyField A k))
    {C : ℝ} (dec : ∀ j b, ‖coeff (coefficientField A j) b‖ ≤ C*FourierSchur.latticeWeight 4 b)
    (m k : Freq) :
    HasSum (fun c => principal (fun c => coeff (coefficientField A c.1) c.2)
      (fun d n => coeff (energyField A n) d) c m k) 0 := by
  have h (j : Fin 2) : Summable (fun b => ‖coeff (coefficientField A j) b‖) :=
    ((FourierSchur.latticeWeight_summable (by decide : 3≤4)).mul_left C).of_nonneg_of_le
      (fun b => norm_nonneg _) (dec j)
  apply principal_hasSum_zero _ _ k m (hcont k) (fun x => ∑ j, freq j k • coefficientField A j x)
  · exact two_series _ fcont h k
  · exact physical_symmetry A k
  · exact interaction_summable (fun c : Channel => coeff (coefficientField A c.1) c.2) dec k

#print axioms cancel
#print axioms two_series
#print axioms frequency_direction
#print axioms physical_symmetry
#print axioms vector_inversion
#print axioms operator_inversion
end
end Schlafli.GeometricFourierPencil

namespace Schlafli.GeometricPrincipalCancellation
open GeometricFourierPencil FourierCoupling PrincipalBridge PhysicalGeneratorBridge SpatialAdjoint
noncomputable section
theorem cancel_scaled (D : Fin 2 → Torus → ThreePolynomialEnergy.Mat) (A : Fin 2 → PhysicalGalerkin.Block)
    (hA : ∀ j, coefficientField D j = field (A j)) (hcont : ∀ k, Continuous (energyField D k))
    {C : ℝ} (hdec : ∀ j b, ‖matrixCoeff (A j) b‖ ≤ C*FourierSchur.latticeWeight 4 b) (m k : Freq) :
    HasSum (fun c => principal (principalCoeff A) (fun d n => coeff (energyField D n) d) c m k) 0 := by
  have hc (j : Fin 2) : Continuous (coefficientField D j) := by
    rw [hA]
    apply assemble.continuous.comp
    apply continuous_pi
    intro i
    apply continuous_pi
    intro l
    exact ((A j) i l).continuous.comp (Homeomorph.finTwoArrow (X:=UnitAddCircle)).symm.continuous
  have dec (j : Fin 2) (b : Freq) : ‖coeff (coefficientField D j) b‖ ≤ C*FourierSchur.latticeWeight 4 b := by
    rw [hA, ← matrixCoeff_integral]
    exact hdec j b
  have zz := (cancel D hc hcont dec m k).const_smul ((2*Real.pi : ℝ):ℂ)
  rw [smul_zero] at zz
  apply zz.congr_fun
  intro c
  simp only [principal, principalCoeff, adjCoeff, map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← smul_sub,
    hA, ← matrixCoeff_integral, real_action]
  exact smul_comm _ _ _
#print axioms cancel_scaled
end
end Schlafli.GeometricPrincipalCancellation
