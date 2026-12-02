import Schlafli.MixedDerivativeCommutator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Schlafli.PhysicalMixedEnergy
open NewtonFourierTail NewtonTorusSmoothing PeriodicTameLimit MixedDerivativeCommutator
open UnitAddTorus MeasureTheory Complex
open scoped BigOperators InnerProductSpace Real
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddLeftInvariant := inferInstanceAs (AddCircle.haarAddCircle.IsAddLeftInvariant)
private def fourierL (n : Mode) : Field →L[ℂ] ℂ :=
  (innerSL ℂ (mFourierLp 2 n)).comp (ContinuousMap.toLp (E:=ℂ) 2 volume ℂ)

private theorem fl (n : Mode) (f : Field) : fourierL n f = coeff f n := by
  have h := mFourierBasis_repr (d:=Fin 3) (f.toLp 2 volume ℂ) n
  rw [HilbertBasis.repr_apply_apply,coe_mFourierBasis,mFourierCoeff_toLp] at h
  exact h

private theorem spaceAdd (n : Mode) (x y : Torus) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,
    Circle.coe_mul,Finset.prod_mul_distrib]

def translate (f : Field) (y : Torus) : Field :=
  ⟨fun x => f (y+x), f.continuous.comp (continuous_const.add continuous_id)⟩
theorem translated_coeff (f : Field) (y : Torus) (n : Mode) :
    coeff (translate f y) n = mFourier n y * coeff f n := by
  unfold coeff mFourierCoeff
  simp only [smul_eq_mul]
  rw [←integral_const_mul,←integral_add_left_eq_self
    (μ:=volume) (fun x : Torus => mFourier n y * (mFourier (-n) x * f x)) y]
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-n) x * f (y+x) = _
  rw [spaceAdd]
  have inv : mFourier n y * mFourier (-n) y = 1 := by
    rw [←mFourier_add,add_neg_cancel,mFourier_zero]; rfl
  calc
    _ = (mFourier n y * mFourier (-n) y) * (mFourier (-n) x * f (y+x)) := by rw [inv,one_mul]
    _ = _ := by ring

def shift (j : Fin 3) (t : ℝ) : Torus := Pi.single j (t : UnitAddCircle)
private theorem along (n : Mode) (j : Fin 3) (t : ℝ) :
    mFourier n (shift j t) = fourier (n j) (t : UnitAddCircle) := by
  unfold mFourier shift
  simp only [ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk; rw [Pi.single_eq_of_ne hk,fourier_eval_zero]
  · simp

def unitI : ℂ := 2 * Real.pi * Complex.I
/-- The strong derivative of the translation in the supremum norm is the
ordinary directional derivative field. We divide its value by 2πi here. -/
def Partial (j : Fin 3) (f v : Field) : Prop :=
  HasDerivAt (fun t : ℝ => translate f (shift j t)) (unitI • v) 0

/-- Pointwise coordinate derivatives with a continuous derivative field give
the strong, uniform-norm derivative on the compact torus. -/
theorem partial_of_pointwise {j : Fin 3} {f v : Field}
    (h : ∀ (x : Torus) (t : ℝ), HasDerivAt (fun r : ℝ => f (shift j r + x))
      (unitI * v (shift j t + x)) t) : Partial j f v := by
  let F := fun r => translate f (shift j r)
  let V := fun r => unitI • translate v (shift j r)
  have hs : Continuous (shift j) :=
    (continuous_single j).comp (AddCircle.continuous_mk' 1)
  have cv : Continuous V := by
    unfold V
    apply Continuous.const_smul
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact v.continuous.comp ((hs.comp continuous_fst).add continuous_snd)
  have iden (t : ℝ) : F t = F 0 + ∫ r in (0:ℝ)..t, V r := by
    ext x
    have hi := (ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).intervalIntegral_comp_comm
      (cv.intervalIntegrable (μ:=volume) 0 t)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r (_ : r ∈ Set.uIcc 0 t) => h x r)
      ((((ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).continuous.comp cv)).intervalIntegrable 0 t)
    change F t x = F 0 x + (∫ r in (0:ℝ)..t, V r) x
    rw [show (∫ r in (0:ℝ)..t, V r) x = ∫ r in (0:ℝ)..t, (V r) x from hi.symm]
    change f (shift j t + x) = f (shift j 0 + x) + ∫ r in (0:ℝ)..t, unitI * v (shift j r+x)
    rw [hh]; abel
  have ft := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable (μ:=volume) 0 0)
    cv.stronglyMeasurable.stronglyMeasurableAtFilter (cv.continuousAt (x:=0))
  have td : HasDerivAt F (V 0) 0 := by
    rw [show F = fun t => F 0 + ∫ r in (0:ℝ)..t, V r from funext iden]
    exact ft.const_add (F 0)
  have init : V 0 = unitI • v := by ext x; simp [V,translate,shift]
  rw [init] at td
  exact td

#print axioms partial_of_pointwise
theorem partial_coeff {j : Fin 3} {f v : Field} (h : Partial j f v) (n : Mode) :
    coeff v n = (n j:ℂ)*coeff f n := by
  have left := ((fourierL n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => fourierL n (translate f (shift j t))) (fourierL n (unitI • v)) 0 at left
  simp_rw [fl,translated_coeff,along] at left
  have right := (hasDerivAt_fourier (1:ℝ) (n j) 0).mul_const (coeff f n)
  have eq := left.unique right
  rw [←fl,_root_.map_smul,fl,smul_eq_mul] at eq
  have nc : unitI ≠ 0 := by unfold unitI; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_left_cancel₀ nc
  convert eq using 1
  simp [unitI, fourier_eval_zero, mul_assoc]

/-- A field obtained by applying the recorded coordinate derivatives to f. -/
inductive Iterated : List (Fin 3) → Field → Field → Prop
  | nil (f : Field) : Iterated [] f f
  | cons {α : List (Fin 3)} {i : Fin 3} {f v w : Field} :
      Iterated α f v → Partial i v w → Iterated (i::α) f w

theorem iterated_coeff {α : List (Fin 3)} {f v : Field} (h : Iterated α f v) (n : Mode) :
    coeff v n = (poly α n:ℂ)*coeff f n := by
  induction h with
  | nil => simp [poly]
  | cons h hv ih => rw [partial_coeff hv,ih]; simp [poly,mul_assoc]

/-- Measured in physical space by the Haar L² integral, for normalized true
directional derivatives. No Fourier-mode identities are assumed. -/
theorem integral_mixed {A U D V Z : Field} {i j : Fin 3} {α : List (Fin 3)}
    (hd : Partial j U D) (hv : Iterated (i::α) D V) (hz : Iterated (i::α) (A*D) Z)
    (ha : Summable (mass 3 (coeff A))) (ham : Summable (mass (α.length+1) (coeff A)))
    (hu : Summable (mass 3 (coeff U))) (hum : Summable (mass (α.length+1) (coeff U))) :
    (∫ x : Torus, ‖Z x - A x * V x‖^2) ≤ rhs (coeff A) (coeff U) α.length := by
  have bound := (physical_mixed A U D V i α j (partial_coeff hd)
    (fun k => by rw [iterated_coeff hv,partial_coeff hd]) ha ham hu hum).2
  have iden (n : Mode) : (poly (i::α) n:ℂ)*coeff (A*D) n - coeff (A*V) n =
        coeff (Z-A*V) n := by
    rw [←fl n (Z-A*V),map_sub,fl,fl,iterated_coeff hz]
  have p := hasSum_sq_mFourierCoeff (d:=Fin 3) ((Z-A*V).toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at p
  have it : (∫ x : Torus, ‖((Z-A*V).toLp 2 volume ℂ) x‖^2) =
      ∫ x : Torus, ‖Z x - A x * V x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume (Z-A*V)] with x hx
    rw [hx]; rfl
  rw [it] at p
  refine (le_of_eq p.tsum_eq.symm).trans ?_
  simp_rw [iden] at bound
  exact bound

#print axioms partial_coeff
#print axioms integral_mixed
end
end Schlafli.PhysicalMixedEnergy


