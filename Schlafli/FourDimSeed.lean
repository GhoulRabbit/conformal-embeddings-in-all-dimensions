import Schlafli.RealGauss
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Pointwise noncharacteristic systems for the analytic reference.
The coordinates below use the original positive metric H, before normalizing
the ordered flag. The scalar column is essential in the slice solve. -/

namespace Schlafli.FourDimSeed
noncomputable section

open RealGauss

abbrev Normal := Fin 5 → ℝ
abbrev SliceData := Fin 6 → ℝ

/-- The coordinates 11,12,13,22,23,33 of a symmetric slice two-tensor. -/
def slots : Fin 6 → Fin 3 × Fin 3 :=
  ![(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)]

def second (i j : Fin 4) : Normal := fun a => B a i j

def rowValue (v : Normal × ℝ) (i j : Fin 4) : ℝ :=
  (∑ a, v.1 a * B a i j) + v.2 * metricLine i j

private theorem metric_symm (i j : Fin 4) : metricLine i j = metricLine j i := by
  have h := congrFun (congrFun metricLine_posDef.isHermitian.eq j) i
  simpa [Matrix.conjTranspose_apply] using h

private theorem row_symm (v : Normal × ℝ) (i j : Fin 4) :
    rowValue v i j = rowValue v j i := by
  unfold rowValue
  simp_rw [B_symm _ i j, metric_symm i j]

/-- The normal and scalar columns of the geometric Cauchy matrix. -/
def sliceMap : (Normal × ℝ) →ₗ[ℝ] SliceData where
  toFun v := fun s => rowValue v (slots s).1.castSucc (slots s).2.castSucc
  map_add' x y := by
    ext s
    simp [rowValue, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    ext s
    simp [rowValue, mul_add, Finset.mul_sum, mul_assoc]

private theorem all_slots (i j : Fin 3) :
    ∃ s, slots s = (i,j) ∨ slots s = (j,i) := by
  fin_cases i <;> fin_cases j <;> decide

theorem sliceMap_injective : Function.Injective sliceMap := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have rows (i j : Fin 3) : rowValue v i.castSucc j.castSucc = 0 := by
    obtain ⟨s, h | h⟩ := all_slots i j
    · simpa [sliceMap, h] using congrFun hv s
    · rw [row_symm]
      simpa [sliceMap, h] using congrFun hv s
  obtain ⟨hc, hb⟩ := flag_separates v.1 v.2 rows
  exact Prod.ext (funext hc) hb

/-- All six prescribed slice entries have a unique normal/scalar solution. -/
def sliceEquiv : (Normal × ℝ) ≃ₗ[ℝ] SliceData :=
  LinearEquiv.ofBijective sliceMap
    ⟨sliceMap_injective,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (show Module.finrank ℝ (Normal × ℝ) = Module.finrank ℝ SliceData by
         simp [Normal, SliceData, Module.finrank_prod])).mp sliceMap_injective⟩

/-- At the center, the other rows of the Cauchy system independently read
the tangent components in a chosen tangent frame. Taking n=3 gives the
initial slice solve; taking n=4 gives the pure-time evolution solve. -/
def centerEquiv (n : ℕ) :
    ((Fin n → ℝ) × (Normal × ℝ)) ≃ₗ[ℝ] ((Fin n → ℝ) × SliceData) :=
  (LinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr sliceEquiv

/-- For each c, the cubic normalization makes the differentiated slice
right-hand side equal to the contractions with B_tc. The normal component
is forced to B_tc and the derivative of the scalar to zero. -/
theorem mixed_derivative {c : Fin 3} {v : Normal × ℝ}
    (h : ∀ i j : Fin 3, rowValue v i.castSucc j.castSucc =
      ∑ a, B a 3 c.castSucc * B a i.castSucc j.castSucc) :
    v = (second 3 c.castSucc, 0) := by
  apply sliceMap_injective
  funext s
  simpa [sliceMap, rowValue, second] using h (slots s).1 (slots s).2

private theorem scale_ne (a : Fin 5) : scale a ≠ 0 := by
  have hw : 0 < wt a := by fin_cases a <;> decide
  exact (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hw) (by norm_num)) : 0 < scale a).ne'

/-- The three normal vectors needed for the three-dimensional analytic
slice theorem are independent, in the coefficient-uniqueness formulation. -/
theorem plane_separates (x y z : ℝ)
    (h : ∀ a, x * B a 0 0 + y * B a 0 1 + z * B a 1 1 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have raw (a : Fin 5) :
      x * (entry a 0 0 : ℝ) + y * (entry a 0 1 : ℝ) + z * (entry a 1 1 : ℝ) = 0 := by
    apply (mul_eq_zero.mp (show scale a * _ = 0 by
      calc
        _ = x * B a 0 0 + y * B a 0 1 + z * B a 1 1 := by unfold B; ring
        _ = 0 := h a)).resolve_left (scale_ne a)
  have h₀ := raw 0
  have h₁ := raw 1
  have h₂ := raw 2
  norm_num [entry, row, Gauss.form, Gauss.upperSlot, Gauss.r₁, Gauss.r₂, Gauss.r₃, Matrix.cons_val_two] at h₀ h₁ h₂
  exact ⟨by linarith, by linarith, by linarith⟩


/-- All 256 Gauss equations for the *named* forms used by the slice map. -/
theorem seedGauss (i j k l : Fin 4) :
    (∑ a, B a i k * B a j l) - (∑ a, B a i l * B a j k) =
      (-3 / 2 : ℝ) * (metricLine i k * metricLine j l -
                         metricLine i l * metricLine j k) := by
  rw [real_gram, real_gram]
  simp only [metric_entry]
  have h : (Gauss.d38 i k j l : ℝ) - (Gauss.d38 i l j k : ℝ) =
      -57 * ((Gauss.h i k : ℝ) * (Gauss.h j l : ℝ) -
             (Gauss.h i l : ℝ) * (Gauss.h j k : ℝ)) := by
    exact_mod_cast Gauss.gauss i j k l
  linarith only [h]

/-- The pure-time row at the center determines both B_tt and u_tt=0. -/
theorem pure_time_derivative {v : Normal × ℝ}
    (h : ∀ i j : Fin 3, rowValue v i.castSucc j.castSucc =
      (∑ a, B a 3 j.castSucc * B a i.castSucc 3) +
      (-3 / 2 : ℝ) * (metricLine 3 3 * metricLine i.castSucc j.castSucc -
        metricLine 3 j.castSucc * metricLine i.castSucc 3)) :
    v = (second 3 3, 0) := by
  apply sliceMap_injective
  funext s
  let i := (slots s).1.castSucc
  let j := (slots s).2.castSucc
  change rowValue v i j = rowValue (second 3 3, 0) i j
  rw [h (slots s).1 (slots s).2]
  simp only [rowValue, second, zero_mul, add_zero]
  linarith only [seedGauss 3 i 3 j]

/-- The cubic correction T_abc in the manuscript (indices may range over
all four coordinates; the coordinate change uses the slice restriction). -/
def cubicCorrection (G : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b c : Fin 4) : ℝ :=
  G a b c - ∑ k, B k a b * B k 3 c

/-- G_abc represents ∂c Γ_ab,t. Its antisymmetric part is prescribed by
the normal-coordinate curvature identity. For the actual seed Gauss forms
the cubic correction is invariant under the two generating transpositions. -/
theorem cubic_symmetry (G : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ a b c, G a b c = G b a c)
    (hc : ∀ a b c, G a b c - G c b a = -(-3 / 2 : ℝ) *
      (metricLine c b * metricLine a 3 - metricLine c 3 * metricLine a b)) :
    (∀ a b c, cubicCorrection G a b c = cubicCorrection G b a c) ∧
    (∀ a b c, cubicCorrection G a b c = cubicCorrection G c b a) := by
  constructor
  · intro a b c
    unfold cubicCorrection
    simp_rw [hs a b c, B_symm _ a b]
  · intro a b c
    unfold cubicCorrection
    have g := seedGauss c a b 3
    have rev (i j k : Fin 4) :
        (∑ r, B r i j * B r 3 k) = ∑ r, B r i j * B r k 3 := by
      simp_rw [B_symm _ 3 k]
    have exchange :
        (∑ r, B r a b * B r c 3) = ∑ r, B r c 3 * B r a b := by
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [rev, rev, exchange]
    linarith only [g, hc a b c]


/-- Columns of a rational, flag-preserving H-orthogonal frame. -/
def rationalFrame : SymForm :=
  !![1,-2,0,-2; 0,3,0,1; 0,0,1,0; 0,0,0,4]

def squareLength : Fin 4 → ℝ := ![3,24,6,8]

private theorem squareLength_pos (i : Fin 4) : 0 < squareLength i := by
  fin_cases i <;> norm_num [squareLength, Matrix.cons_val_two, Matrix.cons_val_three]

theorem rationalFrame_gram :
    rationalFrame.transpose * metricLine * rationalFrame = Matrix.diagonal squareLength := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalFrame,
      metricLine, Matrix.diagonal_apply, squareLength, Matrix.cons_val_two, Matrix.cons_val_three]

/-- Column i divided by its positive H-length. -/
def frame : SymForm :=
  rationalFrame * Matrix.diagonal (fun i => (Real.sqrt (squareLength i))⁻¹)

theorem frame_gram : frame.transpose * metricLine * frame = (1 : SymForm) := by
  unfold frame
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  let D := Matrix.diagonal (fun i => (Real.sqrt (squareLength i))⁻¹)
  change (D * rationalFrame.transpose) * metricLine * (rationalFrame * D) = 1
  rw [show (D * rationalFrame.transpose) * metricLine * (rationalFrame * D) =
      (D * (rationalFrame.transpose * metricLine * rationalFrame)) * D by simp only [Matrix.mul_assoc],
    rationalFrame_gram]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e : i = j
  swap
  · simp [Matrix.diagonal_apply, Matrix.one_apply, e]
  subst j
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
  have hn := (Real.sqrt_pos.mpr (squareLength_pos i)).ne'
  change (√(squareLength i))⁻¹ * squareLength i * (√(squareLength i))⁻¹ = (1 : ℝ)
  field_simp [hn]

theorem frame_det_ne : frame.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse frame_gram

/-- Hence both initial coordinate subspaces are preserved by this actual
orthonormalization. Column j uses only the first j+1 input coordinates. -/
theorem frame_upper (i j : Fin 4) (h : j < i) : frame i j = 0 := by
  have hr : rationalFrame i j = 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.lt_def, rationalFrame, Matrix.cons_val_two, Matrix.cons_val_three] at h ⊢
  simp [frame, Matrix.mul_diagonal, hr]

private theorem nonsing_congr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) :
    Function.Injective (fun C : Matrix (Fin n) (Fin n) ℝ => A.transpose * C * A) := by
  intro C D he
  have hat : IsUnit A.transpose.det := by simpa [Matrix.det_transpose] using isUnit_iff_ne_zero.mpr ha
  have h := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => A.transpose⁻¹ * T * A⁻¹) he
  dsimp only at h
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), Matrix.mul_one] at h
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hat, Matrix.one_mul] using h

def sliceTensor (v : Normal × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => rowValue v i.castSucc j.castSucc

/-- On any ordered basis for the slice, the six augmented equations still
uniquely determine the five normal and one scalar component. -/
theorem flag_separates_in_basis (A : Matrix (Fin 3) (Fin 3) ℝ) (ha : A.det ≠ 0)
    (v : Normal × ℝ)
    (h : A.transpose * sliceTensor v * A = 0) :
    v = 0 := by
  have hh : sliceTensor v = 0 := nonsing_congr A ha (by simpa using h)
  have he := flag_separates v.1 v.2 (fun i j => congrFun (congrFun hh i) j)
  exact Prod.ext (funext he.1) he.2

#print axioms frame_gram
#print axioms frame_det_ne
#print axioms frame_upper
#print axioms flag_separates_in_basis

#print axioms seedGauss
#print axioms pure_time_derivative
#print axioms cubic_symmetry

#print axioms sliceEquiv
#print axioms centerEquiv
#print axioms mixed_derivative
#print axioms plane_separates
end
end Schlafli.FourDimSeed
