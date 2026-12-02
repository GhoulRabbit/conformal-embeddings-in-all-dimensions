import Schlafli.TimeGalerkin
import Mathlib.Analysis.Fourier.AddCircleMulti

namespace Schlafli.PhysicalGalerkin
open Set MeasureTheory UnitAddTorus
open scoped BigOperators
noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Space := UnitAddTorus (Fin 2)
abbrev Mode := Fin 2 → ℤ
abbrev Field := C(Space, ℂ)
abbrev Comps := Fin 3
abbrev Pair (W : Finset Mode) := Comps × W
abbrev State (W : Finset Mode) := Pair W → ℂ
abbrev Block := Comps → Comps → Field
abbrev Order := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)

def coeff (k : Mode) : Field →L[ℂ] ℂ :=
  (innerSL ℂ (mFourierBasis k)).comp (ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure Space) ℂ)

theorem coeff_integral (k : Mode) (f : Field) : coeff k f = mFourierCoeff f k := by
  change innerSL ℂ (mFourierBasis k) (ContinuousMap.toLp (E:=ℂ) 2 volume ℂ f) = _
  rw [innerSL_apply,← HilbertBasis.repr_apply_apply,mFourierBasis_repr,mFourierCoeff_toLp]

def mult (k : Mode) (j : Fin 2) : ℂ := 2 * Real.pi * Complex.I * (k j : ℂ)

def synth {W : Finset Mode} (u : State W) (i : Comps) : Field :=
  ∑ n : W, u (i,n) • mFourier n.val

def part {W : Finset Mode} (u : State W) (i : Comps) (j : Fin 2) : Field :=
  ∑ n : W, u (i,n) • (mult n.val j • mFourier n.val)

def rhs {W : Finset Mode} (A : Fin 2 → Block) (B : Block) (u : State W) (i : Comps) : Field :=
  ∑ j : Comps, (B i j * synth u j +
    (A 0 i j * part u j 0 + A 1 i j * part u j 1))

def column (A : Fin 2 → Block) (B : Block) (i j : Comps) (n : Mode) : Field :=
  B i j * mFourier n +
    (A 0 i j * (mult n 0 • mFourier n) + A 1 i j * (mult n 1 • mFourier n))

theorem rhs_columns {W : Finset Mode} (A : Fin 2 → Block) (B : Block) (u : State W) (i : Comps) :
    rhs A B u i = ∑ k : Pair W, u k • column A B i k.1 k.2.val := by
  rw [Fintype.sum_prod_type]
  simp only [rhs,synth,part,column,Finset.mul_sum,Algebra.mul_smul_comm,
    smul_add,Finset.sum_add_distrib]

def kernel {W : Finset Mode} (A : Fin 2 → Block) (B : Block) (i k : Pair W) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ (coeff i.2.val (column A B i.1 k.1 k.2.val))

theorem coeff_rhs {W : Finset Mode} (A : Fin 2 → Block) (B : Block) (u : State W) (i : Pair W) :
    coeff i.2.val (rhs A B u i.1) = ∑ k : Pair W, kernel A B i k (u k) := by
  rw [rhs_columns,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul]
  simp [kernel, mul_comm]

theorem finite_evolution {a b : ℝ} (hab : a < b) (W : Finset Mode)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc a b))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b)) (x₀ : State W) :
    ∃ u : ℝ → State W, u a = x₀ ∧ ContDiffOn ℝ Order u (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u
        (fun i => mFourierCoeff (rhs (A t) (B t) (u t) i.1 + f t i.1 : Field) i.2.val)
        (Icc a b) t := by
  have hc (i k : Pair W) : ContDiffOn ℝ Order
      (fun t => column (A t) (B t) i.1 k.1 k.2.val) (Icc a b) :=
    ((hb _ _).mul contDiffOn_const).add
      (((ha 0 _ _).mul contDiffOn_const).add ((ha 1 _ _).mul contDiffOn_const))
  have hk (i k : Pair W) : ContDiffOn ℝ Order
      (fun t => kernel (A t) (B t) i k) (Icc a b) :=
    by
      unfold kernel
      apply (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
      exact ((coeff i.2.val).restrictScalars ℝ).contDiff.comp_contDiffOn (hc i k)
  have hforce : ContDiffOn ℝ Order (fun t (i : Pair W) => coeff i.2.val (f t i.1)) (Icc a b) :=
    contDiffOn_pi.mpr fun i => ((coeff i.2.val).restrictScalars ℝ).contDiff.comp_contDiffOn (hf i.1)
  obtain ⟨u,hu,hs,du⟩ := TimeGalerkin.smooth_coupled_modes hab
    (fun t (i k : Pair W) => kernel (A t) (B t) i k) _ hk hforce x₀
  refine ⟨u,hu,hs,fun t ht => ?_⟩
  convert du t ht using 1
  funext i
  rw [← coeff_integral,map_add,coeff_rhs]

def point (x y : ℝ) : Space := ![(x : UnitAddCircle),(y : UnitAddCircle)]

private theorem wave_eval (n : Mode) (x y : ℝ) : mFourier n (point x y) =
    fourier (n 0) (x : UnitAddCircle) * fourier (n 1) (y : UnitAddCircle) := by
  simp [mFourier,point,Fin.prod_univ_two]

private theorem plane_x (n : Mode) (x y : ℝ) :
    HasDerivAt (fun r => mFourier n (point r y)) (mult n 0 * mFourier n (point x y)) x := by
  simp only [wave_eval]
  simpa only [mult,div_one,Complex.ofReal_one,mul_assoc] using
    (hasDerivAt_fourier 1 (n 0) x).mul_const (fourier (n 1) (y : UnitAddCircle))

private theorem plane_y (n : Mode) (x y : ℝ) :
    HasDerivAt (fun r => mFourier n (point x r)) (mult n 1 * mFourier n (point x y)) y := by
  simp only [wave_eval]
  convert (hasDerivAt_fourier 1 (n 1) y).const_mul (fourier (n 0) (x : UnitAddCircle)) using 1
  simp [mult]; ring

/-- The spatial multipliers in the finite IVP are the two physical coordinate
derivatives of the reconstructed field on the periodic cover. -/
theorem physical_partials {W : Finset Mode} (u : State W) (i : Comps) (x y : ℝ) :
    HasDerivAt (fun r => synth u i (point r y)) (part u i 0 (point x y)) x ∧
    HasDerivAt (fun r => synth u i (point x r)) (part u i 1 (point x y)) y := by
  constructor
  · simpa [synth,part,ContinuousMap.sum_apply] using
      HasDerivAt.sum (u:=Finset.univ) (fun (n : W) _ => (plane_x n.val x y).const_mul (u (i,n)))
  · simpa [synth,part,ContinuousMap.sum_apply] using
      HasDerivAt.sum (u:=Finset.univ) (fun (n : W) _ => (plane_y n.val x y).const_mul (u (i,n)))

def truncate (W : Finset Mode) (g : Field) : Field := ∑ n : W, coeff n.val g • mFourier n.val

/-- The finite state is an actual solution of the spatially projected PDE
at every point of T² and up to both time endpoints. -/
theorem projected_evolution {a b : ℝ} (hab : a < b) (W : Finset Mode)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc a b))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b)) (x₀ : State W) :
    ∃ u : ℝ → State W, u a = x₀ ∧ ContDiffOn ℝ Order u (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ i z, HasDerivWithinAt (fun r => synth (u r) i z)
        (truncate W (rhs (A t) (B t) (u t) i + f t i) z) (Icc a b) t := by
  obtain ⟨u,hu,hs,du⟩ := finite_evolution hab W A B f ha hb hf x₀
  refine ⟨u,hu,hs,fun t ht i z => ?_⟩
  have step (n : W) : HasDerivWithinAt (fun r => u r (i,n))
      (coeff n.val (rhs (A t) (B t) (u t) i + f t i)) (Icc a b) t := by
    rw [coeff_integral]
    exact ((ContinuousLinearMap.proj (R:=ℝ) (i,n) : State W →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t (du t ht)
  simpa [synth,truncate,ContinuousMap.sum_apply] using HasDerivWithinAt.sum
    (u:=Finset.univ) (fun (n : W) _ => (step n).mul_const (mFourier n.val z))

#print axioms projected_evolution
#print axioms physical_partials
#print axioms finite_evolution
end
end Schlafli.PhysicalGalerkin


