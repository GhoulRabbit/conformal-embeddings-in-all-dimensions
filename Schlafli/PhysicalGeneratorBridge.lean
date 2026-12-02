import Schlafli.TorusEvolutionEnergy
import Schlafli.PrincipalProduction
import Schlafli.PhysicalCoefficientBridge

namespace Schlafli.PhysicalGeneratorBridge
open PhysicalGalerkin TorusEvolutionEnergy FourierCoupling UnitAddTorus
open scoped BigOperators
noncomputable section

theorem shift (h : Field) (m n : Mode) :
    coeff m (h * mFourier n) = coeff (m-n) h := by
  simp only [coeff_integral, mFourierCoeff]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [show -(m-n) = -m+n by abel, mFourier_add]
  simp only [smul_eq_mul, ContinuousMap.mul_apply]
  ring

private theorem column_entry (A : Fin 2 → Block) (B : Block) (i j : Comps) (m n : Mode) :
    coeff m (column A B i j n) = coeff (m-n) (B i j) +
      (mult n 0 * coeff (m-n) (A 0 i j) + mult n 1 * coeff (m-n) (A 1 i j)) := by
  have pull (s : ℂ) (f g : Field) : f * (s • g) = s • (f*g) := by
    ext x
    change f x * (s * g x) = s * (f x*g x)
    ring
  simp only [column, map_add, pull, map_smul, shift, smul_eq_mul]

def matrixCoeff (B : Block) (z : Freq) : Op Hilbert :=
  (Matrix.toEuclideanLin (fun i j => coeff (mode z) (B i j))).toContinuousLinearMap

theorem matrixCoeff_apply (B : Block) (z : Freq) (x : Hilbert) (i : Comps) :
    matrixCoeff B z x i = ∑ j, coeff (mode z) (B i j) * x j := rfl

/-- `lCell` uses i k, while the characters of the unit torus have derivative 2π i k. -/
def principalCoeff (A : Fin 2 → Block) (c : Channel) : Op Hilbert :=
  ((2*Real.pi : ℝ) : ℂ) • matrixCoeff (A c.1) c.2

def weight (W : Finset Mode) (σ : Mode → ℝ) (m : Freq) : ℝ :=
  if mode m ∈ W then σ (mode m) else 0

def lower (W : Finset Mode) (σ : Mode → ℝ) (B : Block) (m k : Freq) : Op Hilbert :=
  ((weight W σ m * weight W σ k : ℝ) : ℂ) • matrixCoeff B (m-k)

private theorem mode_pair_eq (n : Mode) : mode (pair n) = n := by
  ext i; fin_cases i <;> rfl

private theorem mode_sub (m k : Freq) : mode (m-k) = mode m-mode k := by
  ext i; fin_cases i <;> rfl

private theorem sum_coord {T : Type*} (s : Finset T) (f : T → Hilbert) (i : Comps) :
    (∑ t ∈ s, f t) i = ∑ t ∈ s, f t i := by
  exact map_sum (PiLp.proj 2 (fun _ : Comps => ℂ) i : Hilbert →L[ℂ] ℂ) _ _

private theorem reindex {T : Type*} [AddCommMonoid T] (W : Finset Mode) (f : Freq → T) :
    ∑ k ∈ positions W, f k = ∑ n : W, f (pair n.val) := by
  classical
  rw [positions, Finset.sum_image]
  · exact (Finset.sum_coe_sort W _).symm
  · intro a _ b _ eq
    simpa only [mode_pair_eq] using congrArg mode eq

private theorem blocks_pair {W : Finset Mode} (u : State W) (n : W) (i : Comps) :
    blocks u (pair n.val) i = u (i,n) := by
  simp only [blocks, mode_pair_eq, dif_pos n.property]
  rfl

private theorem weight_pair (W : Finset Mode) (σ : Mode → ℝ) (n : W) :
    weight W σ (pair n.val) = σ n.val := by simp [weight,mode_pair_eq,n.property]

private theorem column_action {W : Finset Mode} (σ : Mode → ℝ) (A : Fin 2 → Block)
    (B : Block) (u : State W) (m : Freq) (n : W) (i : Comps) :
    ((PrincipalProduction.generator (weight W σ) (principalCoeff A) m (pair n.val) +
      lower W σ B m (pair n.val)) (blocks u (pair n.val))) i =
      ∑ j, ((weight W σ m : ℝ) : ℂ) * (FilteredEvolution.damp σ u (j,n)) *
        coeff (mode m) (column A B i j n.val) := by
  simp only [PrincipalProduction.generator, Fin.sum_univ_two, lCell, principalCoeff,
    lower, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, matrixCoeff_apply, blocks_pair, weight_pair,
    Complex.ofReal_mul, mode_sub, mode_pair_eq, column_entry, FilteredEvolution.damp]
  simp only [freq,pair,if_pos rfl,show (1:Fin 2) ≠ 0 by decide,if_false,mult,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [if_true, Complex.ofReal_intCast]
  ring

/-- The exact, finite, three-component physical operator, including both cutoff factors
and the zeroth order term, as a kernel on the integer frequency lattice. -/
theorem blocks_velocity {W : Finset Mode} (σ : Mode → ℝ) (A : Fin 2 → Block)
    (B : Block) (u : State W) (m : Freq) :
    blocks (velocity σ A B u) m =
      FiniteHilbertEnergy.applyK (positions W)
        (fun p k => PrincipalProduction.generator (weight W σ) (principalCoeff A) p k +
          lower W σ B p k) (blocks u) m := by
  classical
  ext i
  rw [FiniteHilbertEnergy.applyK, sum_coord, reindex]
  simp only [column_action]
  by_cases hm : mode m ∈ W
  · simp only [blocks, dif_pos hm]
    change (σ (mode m) : ℂ) * coeff (mode m) (rhs A B (FilteredEvolution.damp σ u) i) = _
    rw [rhs_columns,map_sum,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [map_sum, map_smul, smul_eq_mul,Finset.mul_sum,weight,if_pos hm,mul_assoc]
  · simp [blocks,hm,weight]

open MeasureTheory

abbrev Entries := Comps → Comps → ℂ

def assemble : Entries →L[ℂ] Op Hilbert :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

def entries (B : Block) (y : PrincipalBridge.Torus) : Entries :=
  fun i j => B i j (PhysicalCoefficientBridge.spaceEquiv.symm y)

def field (B : Block) (y : PrincipalBridge.Torus) : Op Hilbert := assemble (entries B y)

/-- The entries assembled from physical scalar coefficients are the actual operator-valued
Fourier integral for the same matrix field on the product circle with normalized Haar measure. -/
theorem matrixCoeff_integral (B : Block) (z : Freq) :
    matrixCoeff B z = PrincipalBridge.coeff (field B) z := by
  let g := fun y => PrincipalBridge.wave (-z) y • entries B y
  have he : Continuous (entries B) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (B i j).continuous.comp (Homeomorph.finTwoArrow (X:=UnitAddCircle)).symm.continuous
  have hw : Continuous (PrincipalBridge.wave (-z)) :=
    ((fourier _).continuous.comp continuous_fst).mul ((fourier _).continuous.comp continuous_snd)
  have hg : Integrable g PrincipalBridge.haar :=
    (hw.smul he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have entry (i j : Comps) : (∫ y, g y ∂PrincipalBridge.haar) i j = coeff (mode z) (B i j) := by
    let p : Entries →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Comps => ℂ) j).comp
        (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Comps => Comps → ℂ) i)
    change p (∫ y, g y ∂PrincipalBridge.haar) = _
    rw [← p.integral_comp_comm hg,PhysicalCoefficientBridge.scalar_coefficient]
    rfl
  have eq : (∫ y, g y ∂PrincipalBridge.haar) = fun i j => coeff (mode z) (B i j) := by
    ext i j; exact entry i j
  change assemble (fun i j => coeff (mode z) (B i j)) = _
  rw [← eq, ← assemble.integral_comp_comm hg, PrincipalBridge.coeff]
  simp only [g, field, map_smul]

#print axioms blocks_velocity
#print axioms matrixCoeff_integral
end
end Schlafli.PhysicalGeneratorBridge
