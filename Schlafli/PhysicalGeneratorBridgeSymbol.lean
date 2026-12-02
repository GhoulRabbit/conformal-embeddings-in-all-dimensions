import Schlafli.PhysicalCoefficientBridge
import Schlafli.FrequencyGain
import Schlafli.TorusEvolutionEnergy

namespace Schlafli.PhysicalGeneratorBridgeSymbol
open MeasureTheory FourierCoupling PhysicalGalerkin TorusEvolutionEnergy UnitAddTorus
open scoped BigOperators
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

def plane (f : PrincipalBridge.Torus → ℂ) (x y : ℝ) := f (x,y)

private theorem circle_coeff (f : UnitAddCircle → ℂ) (n : ℤ) :
    fourierCoeff f n = TorusCoefficientDecay.coeff (fun x : ℝ => f x) n := by
  rw [fourierCoeff_eq_intervalIntegral f n 0,TorusCoefficientDecay.coeff_integral]
  simp [TorusCoefficientDecay.wave,smul_eq_mul]

private theorem wave_cont (a : Freq) : Continuous (PrincipalBridge.wave a) :=
  ((fourier _).continuous.comp continuous_fst).mul ((fourier _).continuous.comp continuous_snd)

/-- The two coefficients on the unit square use the same signs and normalizations as
the Fourier integral of the physical torus field. -/
theorem haar_square (f : PrincipalBridge.Torus → ℂ) (hf : Continuous f) (a : Freq) :
    (∫ y, PrincipalBridge.wave (-a) y * f y ∂PrincipalBridge.haar) =
      TorusCoefficientDecay.coeff₂ (plane f) a.1 a.2 := by
  have integr := ((wave_cont (-a)).mul hf).integrable_of_hasCompactSupport
    (μ:=PrincipalBridge.haar) (HasCompactSupport.of_compactSpace _)
  rw [PrincipalBridge.haar,integral_prod _ integr]
  change (∫ x, (∫ y, (fourier (-a.1) x * fourier (-a.2) y) * f (x,y)
    ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle) = _
  simp_rw [mul_assoc,integral_const_mul]
  change fourierCoeff (fun x => fourierCoeff (fun y => f (x,y)) a.2) a.1 = _
  rw [circle_coeff]
  simp only [circle_coeff, TorusCoefficientDecay.coeff₂, plane]
  rfl

private theorem const_coeff (k : Mode) :
    coeff k (1 : Field) = if (0 : Mode) = k then 1 else 0 := by
  rw [← mFourier_zero]
  change innerSL ℂ (mFourierBasis k) (mFourierLp 2 0) = _
  rw [innerSL_apply, ← HilbertBasis.repr_apply_apply]
  rw [show mFourierLp 2 (0:Mode) = mFourierBasis 0 by simp only [coe_mFourierBasis],
    HilbertBasis.repr_self]
  simp [lp.single_apply,Pi.single_apply,eq_comm]

theorem haar_wave (a : Freq) :
    (∫ y, PrincipalBridge.wave (-a) y ∂PrincipalBridge.haar) = if a=0 then 1 else 0 := by
  have eq := PhysicalCoefficientBridge.scalar_coefficient (1:Field) (mode a)
  rw [const_coeff] at eq
  have ha : (0:Mode)=mode a ↔ a=0 := by
    constructor
    · intro h
      exact (congrArg pair h).symm
    · rintro rfl
      ext i; fin_cases i <;> rfl
  simpa only [ha,smul_eq_mul,ContinuousMap.one_apply,mul_one] using eq.symm

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The full energy field on the product torus, with its constant-in-space reference
and its actual finite family of coefficient fields. -/
def energyField (R : Op E) (basis : ι → Op E) (F : ι → PrincipalBridge.Torus → ℂ)
    (y : PrincipalBridge.Torus) : Op E := R + ∑ i, F i y • basis i

theorem energy_coeff (R : Op E) (basis : ι → Op E)
    (F : ι → FrequencyGain.Direction → PrincipalBridge.Torus → ℂ)
    (d : FrequencyGain.Direction) (hc : ∀ i, Continuous (F i d)) (a : Freq) :
    PrincipalBridge.coeff (energyField R basis (fun i => F i d)) a =
      (if a=0 then R else 0) + FrequencyGain.symbolCoeff basis (fun i e => plane (F i e)) a d := by
  let μ := PrincipalBridge.haar
  let w := PrincipalBridge.wave (-a)
  have hw : Continuous w := wave_cont _
  have h₀ : Integrable (fun y => w y • R) μ :=
    (hw.smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ (i : ι) : Integrable (fun y => (w y * F i d y) • basis i) μ :=
    ((hw.mul (hc i)).smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ y, w y • (R + ∑ i, F i d y • basis i) ∂μ) = _
  simp_rw [smul_add, Finset.smul_sum, smul_smul]
  rw [integral_add h₀ (integrable_finset_sum _ (fun i _ => h₁ i)),
    integral_finset_sum _ (fun i _ => h₁ i), integral_smul_const]
  simp only [integral_smul_const, FrequencyGain.symbolCoeff]
  simp_rw [show ∀ i, (∫ y, (w y * F i d y) ∂μ) = TorusCoefficientDecay.coeff₂
    (plane (F i d)) a.1 a.2 from fun i => haar_square _ (hc i) a]
  change (∫ y, PrincipalBridge.wave (-a) y ∂PrincipalBridge.haar) • R + _ = _
  rw [haar_wave]; split_ifs <;> simp

def descend (f : ℝ → ℝ → ℂ) (px : ∀ y, Function.Periodic (fun x => f x y) 1)
    (py : ∀ x, Function.Periodic (f x) 1) (y : PrincipalBridge.Torus) : ℂ :=
  let gx : ℝ → UnitAddCircle → ℂ := fun x => (py x).lift
  let h : Function.Periodic gx 1 := by
    intro x
    funext q
    induction q using Quotient.inductionOn with
    | _ v => exact px v x
  h.lift y.1 y.2

theorem plane_descend (f : ℝ → ℝ → ℂ) (px py) : plane (descend f px py) = f := rfl

theorem descend_continuous (f : ℝ → ℝ → ℂ) (px py) (hf : Continuous f.uncurry) :
    Continuous (descend f px py) := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (h.prodMap h).continuous_comp_iff.mp hf

/-- Directly usable for the real-plane fields already present in the uniform energy
theorem. Periodicity supplies the actual torus field without any identification premise. -/
theorem periodic_energy_coeff (R : Op E) (basis : ι → Op E)
    (f : ι → FrequencyGain.Direction → ℝ → ℝ → ℂ) (d : FrequencyGain.Direction)
    (C : ι → ℝ) (hf : ∀ i, FrequencyGain.PeriodicFour (f i d) (C i)) (a : Freq) :
    PrincipalBridge.coeff
      (energyField R basis (fun i => descend (f i d) (hf i).px (hf i).py)) a =
      (if a=0 then R else 0) + FrequencyGain.symbolCoeff basis f a d := by
  have h := energy_coeff R basis (fun i _ => descend (f i d) (hf i).px (hf i).py)
    d (fun i => descend_continuous _ _ _ (hf i).reg.continuous) a
  exact h

#print axioms periodic_energy_coeff
end
end Schlafli.PhysicalGeneratorBridgeSymbol
