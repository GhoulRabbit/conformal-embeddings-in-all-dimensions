import Schlafli.DifferentiatedGalerkinData
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Schlafli.PhysicalTimeMultipliers
open Set Filter UnitAddTorus PhysicalGalerkin DifferentiatedGalerkinData DifferentiatedGalerkinTame
open scoped Topology
noncomputable section

def term (q : Mode → ℂ) (k : Mode) (F : Field) : Field :=
  (q k * coeff k F) • mFourier k

def applySymbol (q : Mode → ℂ) (F : Field) : Field := ∑' k, term q k F

private theorem term_bound {q : Mode → ℂ} {m : ℕ} {Q C : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ k, ‖q k‖ ≤ Q*rho k^m) {F : Field} (hf : PureBound (m+3) F C) (k : Mode) :
    ‖term q k F‖ ≤ (Q*((3:ℝ)^(m+3)*C))*decay k := by
  have hn (z : ℂ) (f : Field) : ‖z • f‖ = ‖z‖*‖f‖ := norm_smul z f
  rw [term,hn, norm_mul, mFourier_norm, mul_one]
  calc
    ‖q k‖ * ‖coeff k F‖ ≤ (Q*rho k^m)*‖coeff k F‖ :=
      mul_le_mul_of_nonneg_right (hq k) (norm_nonneg _)
    _ = Q*(rho k^m*‖coeff k F‖) := mul_assoc _ _ _
    _ ≤ Q*((3:ℝ)^(m+3)*C*decay k) := mul_le_mul_of_nonneg_left (decay_of_pure m F hf k) hQ
    _ = _ := by ring

/-- Differentiating a spatial Fourier multiplier in time on the open slab needs a
finite number of uniform physical spatial derivatives of the right-hand side. -/
theorem time_derivative {a b : ℝ} (U V : ℝ → Field) (q : Mode → ℂ) (m : ℕ) {Q B : ℝ}
    (hQ : 0 ≤ Q) (hq : ∀ k, ‖q k‖ ≤ Q*rho k^m)
    (equation : ∀ t ∈ Ioo a b, HasDerivAt U (V t) t)
    (rhs : ∀ t ∈ Ioo a b, PureBound (m+3) (V t) B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {C : ℝ} (initial : PureBound (m+3) (U t₀) C)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => applySymbol q (U s)) (applySymbol q (V t)) t := by
  unfold applySymbol
  apply hasDerivAt_tsum_of_isPreconnected (g:=fun k s => term q k (U s)) (g':=fun k s => term q k (V s)) (decaySummable.mul_left (Q*((3:ℝ)^(m+3)*B)))
    isOpen_Ioo isPreconnected_Ioo (y₀:=t₀)
  · intro k s hs
    have h := ((coeff k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (equation s hs)
    let l : ℂ →L[ℂ] Field := ((ContinuousLinearMap.id ℂ ℂ).smulRight (mFourier k))
    exact (l.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h.const_mul (q k))
  · intro k s hs
    exact term_bound hQ hq (rhs s hs) k
  · exact ht₀
  · exact Summable.of_norm_bounded _ (decaySummable.mul_left (Q*((3:ℝ)^(m+3)*C)))
      (term_bound hQ hq initial)
  · exact ht

#print axioms time_derivative
end
end Schlafli.PhysicalTimeMultipliers
