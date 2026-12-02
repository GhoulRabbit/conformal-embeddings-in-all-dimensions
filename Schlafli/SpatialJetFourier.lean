import Schlafli.SpatialJetCalculus

namespace Schlafli.SpatialJetFourier
open Set Filter UnitAddTorus PhysicalGalerkin DifferentiatedGalerkinData SmoothGalerkinLimit
open SmoothGalerkinLimitPDE SmoothGalerkinLimitJets SpatialJetCalculus
open scoped Topology
noncomputable section

private theorem iu_ne : unitI ≠ 0 := by
  unfold unitI
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

/-- A genuine directional derivative has Fourier coefficient 2π i k_j times its input. -/
theorem coeff_step {a b : ℝ} (ab : a ≤ b) {j : Fin 2} {U V : Slab a b} (h : Next j U V)
    (t : ℝ) (n : Mode) : coeff n (slice ab V t) = mult n j * coeff n (slice ab U t) := by
  let v := slice ab V t
  let u := slice ab U t
  have p : Partial j u (unitI⁻¹ • v) := by
    apply partial_of_pointwise
    intro x r
    have e := h (projIcc a b ab t) x r
    change HasDerivAt (fun h' => U (_,shift j h'+x)) (unitI*(unitI⁻¹ * V (_,shift j r+x))) r
    simpa only [← mul_assoc,mul_inv_cancel₀ iu_ne,one_mul] using e
  have e := partial_coeff p n
  rw [map_smul,smul_eq_mul] at e
  change coeff n v = (unitI*(n j:ℂ))*coeff n u
  calc
    coeff n v = unitI*(unitI⁻¹*coeff n v) := by rw [← mul_assoc,mul_inv_cancel₀ iu_ne,one_mul]
    _ = _ := by rw [e]; ring

theorem coeff_word {a b : ℝ} (ab : a ≤ b) (U : Family a b) (h : Tower U)
    (s : Word) (t : ℝ) (k : Mode) :
    coeff k (slice ab (U s) t) = symbol s k * coeff k (slice ab (U []) t) := by
  induction s with
  | nil => simp [symbol]
  | cons j s ih => rw [coeff_step ab (h j s),ih,symbol]; ring

private theorem norm_tower {a b : ℝ} (U : Family a b) (h : Tower U) (j : Fin 2)
    (p : ℕ) (s : Word) (c : ℂ) : SmoothGalerkinLimitRhs.Tower j p (c • U s) := by
  induction p generalizing s c with
  | zero => trivial
  | succ p ih =>
    refine ⟨(c/unitI) • U (j::s),?_,ih (j::s) (c/unitI)⟩
    intro t x r
    have e := (h j s t x r).const_mul c
    change HasDerivAt (fun h' => c*U s (t,shift j h'+x)) (unitI*((c/unitI)*U (j::s) (t,shift j r+x))) r
    convert e using 1; field_simp [iu_ne]

theorem uniform_pure {a b : ℝ} (ab : a ≤ b) (U : Family a b) (h : Tower U) (s : Word) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, PureBound p (slice ab (U s) t) C :=
  SmoothGalerkinLimitRhs.bound ab p _ (fun j => by simpa only [one_smul] using norm_tower U h j p s 1)

theorem word_field {a b : ℝ} (ab : a ≤ b) (U : Family a b) (h : Tower U) (s : Word)
    (t : ℝ) (ht : t ∈ Icc a b) :
    PhysicalTimeMultipliers.applySymbol (symbol s) (slice ab (U []) t) = slice ab (U s) t := by
  let g := slice ab (U s) t
  obtain ⟨C,_,bound⟩ := uniform_pure ab U h s 3
  have sm : Summable (fun k => coeff k g) := by
    apply Summable.of_norm_bounded _ (decaySummable.mul_left ((3:ℝ)^(0+3)*C))
    intro k
    simpa only [pow_zero,one_mul] using decay_of_pure 0 g (bound t ht) k
  have sg : Summable (mFourierCoeff g) := by
    simpa only [coeff_integral] using sm
  have eq := (hasSum_mFourier_series_of_summable sg).tsum_eq
  unfold PhysicalTimeMultipliers.applySymbol
  convert eq using 2
  funext k
  rw [PhysicalTimeMultipliers.term,← coeff_word ab U h s t k,coeff_integral]

#print axioms word_field
#print axioms uniform_pure
end
end Schlafli.SpatialJetFourier
