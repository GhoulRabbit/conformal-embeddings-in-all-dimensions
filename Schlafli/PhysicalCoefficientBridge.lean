import Schlafli.PhysicalGalerkin
import Schlafli.PrincipalBridge

namespace Schlafli.PhysicalCoefficientBridge
open MeasureTheory UnitAddTorus FourierCoupling
noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def spaceEquiv : PhysicalGalerkin.Space ≃ᵐ PrincipalBridge.Torus := MeasurableEquiv.finTwoArrow
def frequencyEquiv : PhysicalGalerkin.Mode ≃ Freq := finTwoArrowEquiv ℤ
theorem preserving : MeasurePreserving spaceEquiv volume PrincipalBridge.haar :=
  measurePreserving_finTwoArrow (AddCircle.haarAddCircle (T:=1))

theorem wave_eq (k : PhysicalGalerkin.Mode) (x : PhysicalGalerkin.Space) :
    mFourier k x = PrincipalBridge.wave (frequencyEquiv k) (spaceEquiv x) := by
  change (∏ i : Fin 2, fourier (k i) (x i)) = fourier (k 0) (x 0)*fourier (k 1) (x 1)
  exact Fin.prod_univ_two _

theorem fourier_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : PrincipalBridge.Torus → V) (k : PhysicalGalerkin.Mode) :
    mFourierCoeff (f ∘ spaceEquiv) k =
      ∫ y, PrincipalBridge.wave (-(frequencyEquiv k)) y • f y ∂PrincipalBridge.haar := by
  rw [mFourierCoeff]
  simp_rw [wave_eq]
  exact preserving.integral_comp' (fun y => PrincipalBridge.wave (-(frequencyEquiv k)) y • f y)

private theorem normed_ext {V : Type} [NormedAddCommGroup V] (P Q : NormedSpace ℝ V)
    (h : P.toModule = Q.toModule) : P = Q := by
  cases P; cases Q; congr

theorem operator_coefficient {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (f : PrincipalBridge.Torus → Op E) (k : PhysicalGalerkin.Mode) :
    mFourierCoeff (f ∘ spaceEquiv) k = PrincipalBridge.coeff f (frequencyEquiv k) :=
  by
    unfold PrincipalBridge.coeff
    have same : (NormedSpace.complexToReal : NormedSpace ℝ (Op E)) = ContinuousLinearMap.toNormedSpace := by
      apply normed_ext
      apply Module.ext'
      intro r B
      change (r:ℂ) • B = r • B
      exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) r B).symm
    have hh := fourier_integral f k
    rw [same] at hh
    exact hh

theorem scalar_coefficient (h : PhysicalGalerkin.Field) (k : PhysicalGalerkin.Mode) :
    PhysicalGalerkin.coeff k h =
      ∫ y, PrincipalBridge.wave (-(frequencyEquiv k)) y • h (spaceEquiv.symm y) ∂PrincipalBridge.haar := by
  rw [PhysicalGalerkin.coeff_integral]
  convert fourier_integral (fun y => h (spaceEquiv.symm y)) k using 2
  ext x; simp
#print axioms operator_coefficient
#print axioms scalar_coefficient
end
end Schlafli.PhysicalCoefficientBridge


