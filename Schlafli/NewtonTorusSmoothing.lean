import Schlafli.NewtonFourierTail
import Mathlib.Analysis.Fourier.AddCircleMulti

namespace Schlafli.NewtonTorusSmoothing
open MeasureTheory UnitAddTorus NewtonFourierTail
open scoped BigOperators ComplexConjugate
noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Field := C(Torus, ℂ)

/-- The cutoff is a finite set of literal integer frequencies, for any real radius. -/
def modes (t : ℝ) : Finset Mode := by
  classical
  exact (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-⌈t⌉) ⌈t⌉)).filter
    (fun k => weight k ≤ t)

@[simp] theorem mem_modes (k : Mode) (t : ℝ) : k ∈ modes t ↔ weight k ≤ t := by
  classical
  simp only [modes,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_Icc]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro i
  have he := Finset.single_le_sum (f := fun j : Fin 3 => |(k j : ℝ)|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have ha : |(k i : ℝ)| ≤ (⌈t⌉ : ℤ) := by
    unfold weight at h
    linarith [Int.le_ceil t]
  have hleft := (abs_le.mp ha).1
  have hright := (abs_le.mp ha).2
  exact ⟨by exact_mod_cast hleft,by exact_mod_cast hright⟩

/-- The coefficients are integrals against the characters of the actual torus. -/
def coeff (f : Field) (k : Mode) := mFourierCoeff f k
def smooth (t : ℝ) (f : Field) : Field :=
  ∑ k ∈ modes t, coeff f k • mFourier k
def normAt (j : ℕ) (f : Field) := sob j (coeff f)

private def analysisMap :=
  (mFourierBasis (d := Fin 3)).repr.toLinearEquiv.toLinearMap.comp
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure Torus) ℂ).toLinearMap

private theorem analysis_apply (f : Field) (k : Mode) :
    analysisMap f k = coeff f k := by
  change mFourierBasis.repr (ContinuousMap.toLp (E := ℂ) 2 volume ℂ f) k = _
  rw [mFourierBasis_repr, mFourierCoeff_toLp]
  rfl

private theorem analysis_character (k : Mode) :
    analysisMap (mFourier k) = lp.single 2 k (1 : ℂ) := by
  change mFourierBasis.repr (mFourierLp 2 k) = _
  have he : mFourierLp 2 k = mFourierBasis k := by
    simp only [coe_mFourierBasis]
  rw [he, HilbertBasis.repr_self]

theorem coeff_smooth (t : ℝ) (f : Field) :
    coeff (smooth t f) = low t (coeff f) := by
  classical
  funext k
  rw [← analysis_apply]
  simp only [smooth,map_sum,map_smul,analysis_character,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.single_apply]
  by_cases h : k ∈ modes t
  · have hk := (mem_modes k t).1 h
    rw [low,if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb,Ne.symm hb]
    · simp [h]
  · have hk := mt (mem_modes k t).2 h
    rw [low,if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have ne : k ≠ b := by rintro rfl; exact h hb
    simp [ne,Ne.symm ne]

theorem coeff_tail (t : ℝ) (f : Field) :
    coeff (f-smooth t f) = coeff f-low t (coeff f) := by
  funext k
  rw [← analysis_apply,map_sub]
  change analysisMap f k - analysisMap (smooth t f) k = _
  rw [analysis_apply,analysis_apply,coeff_smooth]
  rfl

theorem smoothing_bounds (t : ℝ) (ht : 0 < t) (j q : ℕ) (f : Field)
    (hs : Summable (mass j (coeff f))) (hhigh : Summable (mass (j+q) (coeff f))) :
    normAt (j+q) (smooth t f) ≤ t^q*normAt j f ∧
    normAt j (f-smooth t f) ≤ (t^q)⁻¹*normAt (j+q) f := by
  unfold normAt
  rw [coeff_tail,coeff_smooth]
  exact ⟨(low_gain t ht.le j q _ hs).2,(high_decay t ht j q _ hhigh).2⟩

/-- For a continuous physical field, zero-order summability is automatic
and its squared Fourier norm is the integral of its actual squared modulus. -/
theorem parseval_zero (f : Field) :
    Summable (mass 0 (coeff f)) ∧ normAt 0 f ^ 2 = ∫ x : Torus, ‖f x‖^2 := by
  have h := hasSum_sq_mFourierCoeff (d := Fin 3) (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  have it : (∫ x : Torus, ‖(f.toLp 2 volume ℂ) x‖^2) = ∫ x : Torus, ‖f x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f] with x hx
    rw [hx]
  rw [it] at h
  have h' : HasSum (mass 0 (coeff f)) (∫ x : Torus, ‖f x‖^2) := by
    change HasSum (fun k => (weight k ^ 0 * ‖mFourierCoeff f k‖)^2) _
    simpa only [pow_zero,one_mul] using h
  refine ⟨h'.summable, ?_⟩
  rw [normAt,sob,h'.tsum_eq,Real.sq_sqrt (by positivity)]

theorem coeff_real (f : Field) (hf : ∀ x, conj (f x) = f x) (k : Mode) :
    conj (coeff f k) = coeff f (-k) := by
  unfold coeff mFourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,smul_eq_mul,map_mul,hf,← mFourier_neg]

theorem smooth_real (t : ℝ) (f : Field) (hf : ∀ x, conj (f x) = f x) (x : Torus) :
    conj (smooth t f x) = smooth t f x := by
  classical
  have hneg (k : Mode) (hk : k ∈ modes t) : -k ∈ modes t := by
    simpa [mem_modes,weight] using hk
  simp only [smooth,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,map_sum]
  apply Finset.sum_nbij' Neg.neg Neg.neg hneg hneg (by simp) (by simp)
  intro k hk
  rw [map_mul, coeff_real f hf,← mFourier_neg]

#print axioms coeff_smooth
#print axioms coeff_tail
#print axioms smoothing_bounds
#print axioms parseval_zero
#print axioms smooth_real
end
end Schlafli.NewtonTorusSmoothing
