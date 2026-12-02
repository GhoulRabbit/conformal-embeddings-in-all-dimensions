import Schlafli.FourPrincipalAnnihilator
import Schlafli.CommonKernel
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Relating the moving geometric principal symbol to the certified quartic by its
six annihilated forms. The change of row basis need not be supplied. -/
namespace Conformal49.ReferenceCharacteristics
open Matrix Schlafli Schlafli.FourSymbolStability
open scoped Topology
noncomputable section

private theorem pair_trace (U V : Frame) : CommonKernel.pair U V = (U * V.transpose).trace := rfl

theorem pair_congruence (A U V : Frame) :
    CommonKernel.pair (A * U * A.transpose) V =
      CommonKernel.pair U (A.transpose * V * A) := by
  simp only [pair_trace, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]

/-- The determinant of any symmetric pencil annihilating the transformed model forms
is the model determinant in dual coordinates, up to a nonzero scalar. Invertibility
in a single frequency suffices to prove that the change of equation basis is invertible. -/
theorem determinant_from_normal_forms (a : Coeff) (A : Frame) (hA : A.det ≠ 0)
    (symm : ∀ l i j, a l i j = a l j i)
    (normal : ∀ l n, CommonKernel.pair (a l) (A.transpose * RealGauss.B n * A) = 0)
    (metric : ∀ l, CommonKernel.pair (a l) (A.transpose * metricLine * A) = 0)
    {η : X} (nonchar : polynomial (a,η) ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ ξ, polynomial (a,ξ) =
      d * polynomial (base, (frequencyEquiv A hA).symm ξ) := by
  have hs (l : Fin 4) : (show Frame from a l).transpose = a l := by
    ext i j
    exact symm l j i
  have hc (l : Fin 4) : ∃ c, changeCoordinates A a l = CommonKernel.combination c := by
    apply CommonKernel.exists_coefficients
    · have h : Matrix.transpose (changeCoordinates A a l) = changeCoordinates A a l := by
        simp only [changeCoordinates, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
          Matrix.mul_assoc]
      exact fun i j => congrFun (congrFun h j) i
    · exact fun n => (pair_congruence A (a l) _).trans (normal l n)
    · exact (pair_congruence A (a l) _).trans (metric l)
  choose rows hB using hc
  let B : Frame := rows
  have eh : changeCoordinates A a = reframe B base := funext hB
  let e := frequencyEquiv A hA
  have eqn (ξ : X) : polynomial (a,e ξ) * A.det = B.det * polynomial (base,ξ) := by
    have h := congrArg (fun v : Coeff => (pencil v ξ).det) eh
    simpa only [pencil_changeCoordinates, pencil_reframe, Matrix.det_mul, Matrix.det_transpose,
      polynomial, e, frequencyEquiv_apply] using h
  have reg : B.det ≠ 0 := by
    intro hz
    have h := eqn (e.symm η)
    rw [e.apply_symm_apply, hz, zero_mul] at h
    exact (mul_ne_zero nonchar hA) h
  refine ⟨B.det / A.det, div_ne_zero reg hA, fun ξ => ?_⟩
  have h := eqn (e.symm ξ)
  rw [e.apply_symm_apply] at h
  change polynomial (a,ξ) = B.det / A.det * polynomial (base,e.symm ξ)
  field_simp [hA]
  linear_combination h

theorem transverse_determinant_ne_zero (F : FourDimReconstruction.E → FourDimReconstruction.W)
    (x : X) : polynomial (FourDimReconstruction.principalCoefficient F x, FourDimReconstruction.axis 3) ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply FourDimReconstruction.transverse_symbol_injective F x
  simpa only [FourDimReconstruction.moving_pencil_action] using huv

end
end Conformal49.ReferenceCharacteristics
