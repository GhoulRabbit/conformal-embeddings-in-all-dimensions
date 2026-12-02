import Conformal49.ReferenceNeighborhood
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Reduction of a simple characteristic of the actual four-by-four pencil.
A single nonzero cofactor gives smooth polarizations and an explicit inverse
on the compatible subspace, including at det = 0. -/
namespace Conformal49.CharacteristicReduction

open Matrix Schlafli Schlafli.FourSymbolStability
open scoped Matrix
noncomputable section

abbrev I := Fin 4
abbrev Mat := Matrix I I ℝ

private def detRows : ContinuousMultilinearMap ℝ (fun _ : I => X) ℝ :=
  { (Matrix.detRowAlternating : AlternatingMap ℝ X ℝ I).toMultilinearMap with
    cont := (continuous_id : Continuous (fun m : Mat => m)).matrix_det }

private theorem row_determinant (A B : Mat) (i : I) :
    (A.updateRow i (B i)).det = ∑ j, A.adjugate j i * B i j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose]
  rfl

set_option maxHeartbeats 1600000 in
private theorem jacobi (A B : Mat) :
    detRows.linearDeriv A B = ∑ i, ∑ j, A.adjugate j i * B i j := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A.updateRow i (B i)).det = _
  exact row_determinant A B i

private theorem pencil_line (a : Coeff) (ξ v : X) (s : ℝ) :
    pencil a (ξ + s • v) = pencil a ξ + s • pencil a v := by
  ext i j
  simp only [pencil,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Jacobi's formula in a frequency direction, valid even when the matrix is singular. -/
theorem pencil_derivative (a : Coeff) (ξ v : X) :
    fderiv ℝ polynomial (a,ξ) (0,v) = ∑ i, ∑ j, (pencil a ξ).adjugate j i * pencil a v i j := by
  let A : I → X := pencil a ξ
  let B : I → X := pencil a v
  have line {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u w : Y) :
      HasDerivAt (fun s : ℝ => u + s • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u)
  have e := (polynomial_smooth.differentiable le_rfl (a,ξ)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    ((hasDerivAt_const 0 a).prodMk (line ξ v)) (by simp)
  have m := (detRows.hasFDerivAt A).comp_hasDerivAt_of_eq (0:ℝ) (line A B) (by simp)
  change HasDerivAt (fun s : ℝ => (pencil a (ξ + s • v)).det) _ 0 at e
  change HasDerivAt (fun s : ℝ => Matrix.det (A + s • B)) _ 0 at m
  simp only [pencil_line] at e
  exact (e.unique m).trans (jacobi A B)

theorem exists_cofactor {a : Coeff} {ξ : X} (regular : gradient (a,ξ) ≠ 0) :
    ∃ i j : I, (pencil a ξ).adjugate i j ≠ 0 := by
  by_contra! zero
  apply regular
  funext k
  change fderiv ℝ polynomial (a,ξ) (0,unitVector k) = 0
  simp only [pencil_derivative,zero,zero_mul,Finset.sum_const_zero]

def gauge (A : Mat) (i j : I) : Mat := A.updateRow j (Pi.single i 1)

def right (A : Mat) (i j : I) : X := (gauge A i j)⁻¹ *ᵥ Pi.single j 1

def left (A : Mat) (i : I) : X := A.adjugate i

def correct (A : Mat) (i j : I) (y : X) : X := (gauge A i j)⁻¹ *ᵥ y

theorem gauge_det (A : Mat) (i j : I) : (gauge A i j).det = A.adjugate i j :=
  (Matrix.adjugate_apply A i j).symm

private theorem gauge_action (A : Mat) (i j : I) (v : X) :
    gauge A i j *ᵥ v = Function.update (A *ᵥ v) j (v i) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [gauge,Matrix.mulVec,Matrix.updateRow_self,single_dotProduct]
  · simp [gauge,Matrix.mulVec,Matrix.updateRow_ne h,Function.update_of_ne h]

theorem kernel_normalization (A : Mat) {i j : I} (h : A.adjugate i j ≠ 0)
    (v : X) (hv : A *ᵥ v = 0) : v = v i • right A i j := by
  have unit : IsUnit (gauge A i j).det := isUnit_iff_ne_zero.mpr ((gauge_det A i j).trans_ne h)
  have points : gauge A i j *ᵥ v = v i • (Pi.single j 1 : X) := by
    rw [gauge_action,hv]
    ext k
    by_cases eq : k = j
    · subst k; simp
    · simp [Pi.single_apply,eq,Ne.symm eq,Function.update_of_ne eq]
  calc
    v = (gauge A i j)⁻¹ *ᵥ (gauge A i j *ᵥ v) := by
      rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,one_mulVec]
    _ = _ := by rw [points,Matrix.mulVec_smul]; rfl

private theorem adj_column (A : Mat) (char : A.det = 0) (k : I) :
    A *ᵥ (fun b => A.adjugate b k) = 0 := by
  funext l
  change (A * A.adjugate) l k = 0
  simp [Matrix.mul_adjugate,char]

theorem adj_factor (A : Mat) (char : A.det = 0) {i j : I} (h : A.adjugate i j ≠ 0)
    (u v : I) : A.adjugate u v = right A i j u * left A i v := by
  have e := congrFun (kernel_normalization A h _ (adj_column A char v)) u
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm,left] using e

theorem right_kernel (A : Mat) (char : A.det = 0) {i j : I} (h : A.adjugate i j ≠ 0) :
    A *ᵥ right A i j = 0 := by
  have col := kernel_normalization A h _ (adj_column A char j)
  have z := adj_column A char j
  rw [col,Matrix.mulVec_smul] at z
  exact (smul_eq_zero.mp z).resolve_left h

theorem left_annihilates (A : Mat) (char : A.det = 0) (i : I) (v : X) :
    left A i ⬝ᵥ (A *ᵥ v) = 0 := by
  change (A.adjugate *ᵥ (A *ᵥ v)) i = 0
  simp [mulVec_mulVec,adjugate_mul,char]

/-- The error of the gauge inverse is precisely one scalar obstruction in
the distinguished row. In particular this gives a right inverse on its kernel. -/
theorem correction_residual (A : Mat) (char : A.det = 0) {i j : I} (h : A.adjugate i j ≠ 0) (y : X) :
    y - A *ᵥ correct A i j y = Pi.single j ((left A i ⬝ᵥ y) / A.adjugate i j) := by
  let u := correct A i j y
  have unit := isUnit_iff_ne_zero.mpr ((gauge_det A i j).trans_ne h)
  have eqn : Function.update (A *ᵥ u) j (u i) = y := by
    rw [← gauge_action]
    simp only [u,correct,mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,one_mulVec]
  let d := y j - (A *ᵥ u) j
  have oneRow : y - A *ᵥ u = Pi.single j d := by
    ext k
    by_cases e : k = j
    · subst k; simp [d]
    · have comp := congrFun eqn k
      rw [Function.update_of_ne e] at comp
      simp [Pi.single_apply, e,Ne.symm e,← comp]
  have scalar := congrArg (fun v => left A i ⬝ᵥ v) oneRow
  change left A i ⬝ᵥ (y - A *ᵥ u) = left A i ⬝ᵥ Pi.single j d at scalar
  rw [dotProduct_sub,left_annihilates A char,sub_zero,dotProduct_single] at scalar
  have hd : d = (left A i ⬝ᵥ y) / A.adjugate i j :=
    (eq_div_iff h).mpr (by simpa [left,mul_comm] using scalar.symm)
  exact oneRow.trans (congrArg (Pi.single j) hd)

theorem compatible_iff (A : Mat) (char : A.det = 0) {i j : I} (h : A.adjugate i j ≠ 0) (y : X) :
    A *ᵥ correct A i j y = y ↔ left A i ⬝ᵥ y = 0 := by
  constructor
  · intro solved; rw [← solved]; exact left_annihilates A char i _
  · intro ok
    have eqn := correction_residual A char h y
    rw [ok,zero_div,Pi.single_zero,sub_eq_zero] at eqn
    exact eqn.symm

/-- The remaining scalar amplitude propagates at the frequency gradient
of the determinant, with no undetermined proportionality factor. -/
theorem transport_symbol (a : Coeff) (ξ v : X) (char : polynomial (a,ξ) = 0)
    {i j : I} (h : (pencil a ξ).adjugate i j ≠ 0) :
    left (pencil a ξ) i ⬝ᵥ (pencil a v *ᵥ right (pencil a ξ) i j) =
      fderiv ℝ polynomial (a,ξ) (0,v) := by
  rw [pencil_derivative]
  unfold dotProduct
  simp only [mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [adj_factor _ char h l k]
  ring

end
end Conformal49.CharacteristicReduction
