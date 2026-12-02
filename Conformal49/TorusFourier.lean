import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Real.Pi.Bounds

/-! Cartesian derivatives of the actual four-torus Fourier coefficients.
The translation argument is the one used for the three-coordinate torus
in the companion proof, here applied to the four physical coordinates. -/
namespace Conformal49.TorusFourier
open Set Filter MeasureTheory UnitAddTorus Matrix
open scoped BigOperators Topology ContDiff
noncomputable section
abbrev X := Fin 4 → ℝ
abbrev Torus := UnitAddTorus (Fin 4)
abbrev Field := C(Torus, ℂ)
abbrev Mode := Fin 4 → ℤ

def coeff (f : Field) (k : Mode) := mFourierCoeff f k

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

def shift (i : Fin 4) (t : ℝ) : Torus := Pi.single i (t : UnitAddCircle)
def freq (i : Fin 4) (k : Mode) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)
def AxisDeriv (f g : Field) (i : Fin 4) : Prop :=
  ∀ x t, HasDerivAt (fun r : ℝ => f (shift i r + x)) (g (shift i t + x)) t

private theorem m_add (k : Mode) (u v : Torus) : mFourier k (u+v) = mFourier k u*mFourier k v := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,
    Circle.coe_mul,Finset.prod_mul_distrib]

private theorem m_shift (i : Fin 4) (k : Mode) (t : ℝ) :
    mFourier k (shift i t) = Complex.exp (freq i k*t) := by
  change (∏ j, fourier (k j) ((Pi.single i (t : UnitAddCircle) : Torus) j)) = _
  rw [Finset.prod_eq_single i]
  · simp only [Pi.single_eq_same,fourier_coe_apply,Complex.ofReal_one,div_one,freq]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    change fourier (k j) ((0:ℝ) : UnitAddCircle) = 1
    rw [fourier_coe_apply]; simp
  · simp

theorem m_norm (k : Mode) (x : Torus) : ‖mFourier k x‖=1 := by
  simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]

/-- Fourier coefficient of a Cartesian derivative. The hypothesis uses ordinary
real derivatives along lifted coordinate lines and two continuous torus fields. -/
theorem coeff_derivative {f g : Field} {i : Fin 4} (df : AxisDeriv f g i) (k : Mode) :
    coeff g k = freq i k * coeff f k := by
  let z := freq i (-k)
  let a (t : ℝ) (x : Torus) := shift i t + x
  let κ (x : Torus) := mFourier (-k) x
  let G (t : ℝ) (x : Torus) := κ (a t x) * f (a t x)
  let G' (t : ℝ) (x : Torus) := (z*κ (a t x))*f (a t x) + κ (a t x)*g (a t x)
  have da (t : ℝ) : Continuous (a t) := continuous_const.add continuous_id
  have ck : Continuous κ := (mFourier (-k)).continuous
  have cG (t : ℝ) : Continuous (G t) := (ck.comp (da t)).mul (f.continuous.comp (da t))
  have cG' (t : ℝ) : Continuous (G' t) := (((continuous_const.mul (ck.comp (da t))).mul
    (f.continuous.comp (da t))).add ((ck.comp (da t)).mul (g.continuous.comp (da t))))
  have dk (x : Torus) (t : ℝ) : HasDerivAt (fun r => κ (a r x)) (z*κ (a t x)) t := by
    have eq (r : ℝ) : κ (a r x) = Complex.exp (z*r)*κ x := by
      exact (m_add _ _ _).trans (by rw [m_shift])
    simp_rw [eq]
    convert (((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul z).cexp.mul_const (κ x)) using 1
    simp [mul_comm,mul_left_comm,mul_assoc]
  have dG (x : Torus) (t : ℝ) : HasDerivAt (fun r => G r x) (G' t x) t :=
    (dk x t).mul (df x t)
  have bnd (t : ℝ) (x : Torus) : ‖G' t x‖ ≤ ‖z‖*‖f‖+‖g‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [norm_mul,κ,m_norm,mul_one]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    · simp only [norm_mul,κ,m_norm,one_mul]
      exact g.norm_coe_le_norm _
  have di := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=G) (F':=G') (x₀:=(0:ℝ))
    (μ:=(volume : Measure Torus)) (ε:=1) (bound:=fun _ => ‖z‖*‖f‖+‖g‖)
    zero_lt_one (Filter.Eventually.of_forall fun t => (cG t).aestronglyMeasurable)
    ((cG 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cG' 0).aestronglyMeasurable (Filter.Eventually.of_forall fun x t _ => bnd t x)
    (integrable_const _) (Filter.Eventually.of_forall fun x t _ => dG x t)
  have const (t : ℝ) : (∫ x, G t x) = coeff f k :=
    integral_add_left_eq_self (μ:=(volume : Measure Torus)) (fun x => κ x * f x) (shift i t)
  have eq0 : (∫ x, G' 0 x) = 0 := by
    have co := di.2
    simp_rw [const] at co
    exact co.unique (hasDerivAt_const _ _)
  have i0 (x : Torus) : a 0 x = x := by simp [a,shift]
  have ints (v : Field) : Integrable (fun x => κ x * v x) (volume : Measure Torus) :=
    (ck.mul v.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [G',i0,mul_assoc] at eq0
  rw [integral_add ((ints f).const_mul z) (ints g),integral_const_mul] at eq0
  change z*coeff f k + coeff g k = 0 at eq0
  have hz : z = -freq i k := by simp [z,freq]
  rw [hz,neg_mul] at eq0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,add_comm] using eq0)

theorem iterated_coeff (i : Fin 4) (v : ℕ → Field)
    (dv : ∀ r, AxisDeriv (v r) (v (r+1)) i) (j : ℕ) (k : Mode) :
    coeff (v j) k = (freq i k)^j * coeff (v 0) k := by
  induction j with
  | zero => simp
  | succ j ih => rw [coeff_derivative (dv j),ih,pow_succ]; ring


theorem coeff_sup (f : Field) (k : Mode) : ‖coeff f k‖ ≤ ‖f‖ := by
  change ‖∫ z : Torus, mFourier (-k) z * f z‖ ≤ ‖f‖
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ _z : Torus, ‖f‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
      exact Filter.Eventually.of_forall fun z => by
        change ‖mFourier (-k) z * f z‖ ≤ ‖f‖
        rw [norm_mul,m_norm,one_mul]
        exact f.norm_coe_le_norm z
    _ = _ := by simp

def descend (x : X) : Torus := fun i => (x i : UnitAddCircle)

def vec (k : Mode) : X := fun i => (k i : ℝ)

def angular (k : Mode) : X := (2*Real.pi) • vec k

theorem character (k : Mode) (x : X) : mFourier k (descend x) =
    Complex.exp (Complex.I * (((angular k ⬝ᵥ x : ℝ) : ℂ))) := by
  unfold mFourier
  simp only [ContinuousMap.coe_mk,descend,fourier_coe_apply,Complex.ofReal_one,div_one]
  unfold angular vec dotProduct
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  rw [Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl; intro i _
  congr 1
  ring

end
end Conformal49.TorusFourier
