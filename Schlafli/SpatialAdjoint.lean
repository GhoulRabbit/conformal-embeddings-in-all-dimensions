import Schlafli.ThreeSmoothChart
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Schlafli.SpatialAdjoint
open scoped InnerProductSpace
open Matrix ThreePolynomialEnergy ThreeMovingGeometry ThreeMovingPencil
noncomputable section

def basisVector (j : I) : Point := fun i => if i=j then 1 else 0
def gram (M : Mat) : Mat := fun i j =>
  energy (centered M) (pc M) (qc M) (basisVector i) (basisVector j)

private def mix (a b c : ℝ) (u v w : Point) : Point :=
  fun i => a*u i+b*v i+c*w i

private theorem act_mix (M : Mat) (a b c : ℝ) (u v w : Point) :
    act M (mix a b c u v w) = mix a b c (act M u) (act M v) (act M w) := by
  funext i; unfold act mix; ring

private theorem energy_mix (B : Mat) (p q a b c : ℝ) (u v w y : Point) :
    energy B p q (mix a b c u v w) y =
    a*energy B p q u y + b*energy B p q v y + c*energy B p q w y := by
  have step (i : I) : component B p q (mix a b c u v w) y i =
      a*component B p q u y i+b*component B p q v y i+c*component B p q w y i := by
    unfold component
    rw [act_mix,act_mix]; unfold pairing mix; ring
  unfold energy
  rw [step, step, step]; ring

private theorem coordinates (M : Mat) (j : I) :
    act M (basisVector j) =
    mix (M 0 j) (M 1 j) (M 2 j) (basisVector 0) (basisVector 1) (basisVector 2) := by
  funext i
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [act,basisVector,mix]

/-- The real Gram matrix of the project energy satisfies the precise
intertwining equation, in the row/column convention used by Fourier matrices. -/
theorem gram_matrix (M : Mat) : gram M * M = M.transpose * gram M := by
  ext i j
  have h := arbitrary_symmetrizes M (basisVector i) (basisVector j)
  change energy (centered M) (pc M) (qc M) (act M (basisVector i)) (basisVector j) =
    energy (centered M) (pc M) (qc M) (basisVector i) (act M (basisVector j)) at h
  rw [symmetric _ _ _ (basisVector i),coordinates,coordinates,energy_mix,energy_mix] at h
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, gram]
  have sy (k : I) := symmetric (centered M) (pc M) (qc M) (basisVector k) (basisVector i)
  rw [sy 0,sy 1,sy 2] at h
  linarith only [h]

abbrev Hilbert := EuclideanSpace ℂ I
abbrev Operator := Hilbert →L[ℂ] Hilbert
def complexMatrix (A : Mat) : Matrix I I ℂ := A.map Complex.ofRealHom
def operator (A : Mat) : Operator :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (complexMatrix A))

private theorem mul_operator (A B : Mat) :
    operator (A*B) = (operator A).comp (operator B) := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toEuclideanLin (complexMatrix (A*B)) x =
    Matrix.toEuclideanLin (complexMatrix A) (Matrix.toEuclideanLin (complexMatrix B) x)
  apply (WithLp.equiv 2 (I → ℂ)).injective
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply, complexMatrix, Matrix.map_mul,
    Matrix.mulVec_mulVec]

theorem transpose_operator (A : Mat) :
    operator A.transpose = ContinuousLinearMap.adjoint (operator A) := by
  have h : complexMatrix A.transpose = (complexMatrix A).conjTranspose := by
    ext i j; simp [complexMatrix, Matrix.conjTranspose_apply]
  unfold operator
  rw [h,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_toContinuousLinearMap]

theorem complex_symmetrizes (M : Mat) :
    (operator (gram M)).comp (operator M) =
    (ContinuousLinearMap.adjoint (operator M)).comp (operator (gram M)) := by
  rw [← transpose_operator,← mul_operator,← mul_operator, gram_matrix]

/-- The symbol of the actual geometric jet induces the pointwise adjoint
identity for complex Fourier amplitudes, with no real-vector restriction. -/
theorem geometric_symmetrizes (z : Jet) (w : Transverse) :
    (operator (gram (normalized z w))).comp (operator (normalized z w)) =
    (ContinuousLinearMap.adjoint (operator (normalized z w))).comp
      (operator (gram (normalized z w))) := complex_symmetrizes _

theorem self_adjoint_energy (M : Mat) :
    ContinuousLinearMap.adjoint (operator (gram M)) = operator (gram M) := by
  rw [← transpose_operator]
  apply congrArg operator
  ext i j
  exact symmetric _ _ _ (basisVector j) (basisVector i)

private theorem raw_scale (z : Jet) (ξ : Point) (t : ℝ) :
    raw z (t • ξ) = t • raw z ξ := by
  have off : offTwice (t • ξ) = t • offTwice ξ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [offTwice, Matrix.smul_apply, smul_eq_mul]
  ext i j
  simp only [raw,off,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem normalized_scale (z : Jet) (w : Transverse) (t : ℝ) :
    normalized z (t • w) = t • normalized z w := by
  have tr : (![ (t • w).1, (t • w).2, -(t • w).1-(t • w).2] : Point) =
      t • (![w.1,w.2,-w.1-w.2] : Point) := by
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  rw [normalized, tr, raw_scale, Matrix.mul_smul]
  exact (smul_neg t _).symm

/-- The Fourier energy is evaluated at the unit direction, whereas the
actual first-order pencil is evaluated at the full, unnormalized frequency. -/
theorem geometric_frequency (z : Jet) (direction : Transverse) (radius : ℝ) :
    (operator (gram (normalized z direction))).comp (operator (normalized z (radius • direction))) =
    (ContinuousLinearMap.adjoint (operator (normalized z (radius • direction)))).comp
      (operator (gram (normalized z direction))) := by
  rw [normalized_scale,← transpose_operator,← mul_operator,← mul_operator]
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, gram_matrix]

/-- Identify the quadratic form used to construct the symmetrizer with its
coordinate Gram matrix. The normalization is unchanged for complex modes. -/
theorem energy_coordinates (M : Mat) (x y : Point) :
    energy (centered M) (pc M) (qc M) x y = ∑ i, ∑ j, x i * gram M i j * y j := by
  let B := centered M
  let p := pc M
  let q := qc M
  have rep (v : Point) : mix (v 0) (v 1) (v 2) (basisVector 0) (basisVector 1) (basisVector 2) = v := by
    funext i; fin_cases i <;> simp (config := {decide := true}) [mix,basisVector]
  have lin (u v : Point) : energy B p q u v =
      u 0*energy B p q (basisVector 0) v + u 1*energy B p q (basisVector 1) v +
      u 2*energy B p q (basisVector 2) v := by
    simpa only [rep] using energy_mix B p q (u 0) (u 1) (u 2) (basisVector 0) (basisVector 1) (basisVector 2) v
  have right (i : I) : energy B p q (basisVector i) y =
      y 0*gram M i 0 + y 1*gram M i 1 + y 2*gram M i 2 := by
    rw [symmetric,lin y]
    simp only [gram]
    rw [symmetric B p q (basisVector 0) (basisVector i),
        symmetric B p q (basisVector 1) (basisVector i),symmetric B p q (basisVector 2) (basisVector i)]
  change energy B p q x y = _
  rw [lin x y, right, right, right]
  simp only [Fin.sum_univ_three]; ring

/-- Complex Fourier modes have the sum of the two real physical energies.
This gives the same quantitative coercivity for complex amplitudes. -/
theorem complex_energy (M : Mat) (u : Hilbert) :
    (⟪u, operator (gram M) u⟫_ℂ).re =
      energy (centered M) (pc M) (qc M) (fun i => (u i).re) (fun i => (u i).re) +
      energy (centered M) (pc M) (qc M) (fun i => (u i).im) (fun i => (u i).im) := by
  rw [energy_coordinates,energy_coordinates,EuclideanSpace.inner_eq_star_dotProduct]
  change (dotProduct ((WithLp.equiv 2 _) (Matrix.toEuclideanLin (complexMatrix (gram M)) u))
    (star ((WithLp.equiv 2 _) u))).re = _
  rw [Matrix.piLp_equiv_toEuclideanLin_apply]
  simp [Matrix.mulVec,dotProduct,complexMatrix,Fin.sum_univ_three,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def]
  ring

theorem hilbert_coercive (z : Jet) (hg : Good z) (w : Transverse) (hw : w ∈ directions) (u : Hilbert) :
    (81/800:ℝ)*‖u‖^2 ≤ (⟪u, operator (gram (normalized z w)) u⟫_ℂ).re := by
  have hn : ‖u‖^2 = squareNorm (fun i => (u i).re) + squareNorm (fun i => (u i).im) := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ,EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,squareNorm,Fin.sum_univ_three,Complex.mul_re,Complex.add_re,Complex.star_def]
    ring
  rw [hn,mul_add,complex_energy]
  exact add_le_add (hg.2.2 w hw _) (hg.2.2 w hw _)

#print axioms hilbert_coercive
#print axioms gram_matrix
#print axioms geometric_symmetrizes
#print axioms self_adjoint_energy
#print axioms geometric_frequency
end
end Schlafli.SpatialAdjoint


