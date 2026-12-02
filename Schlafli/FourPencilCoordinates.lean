import Schlafli.FourPencilFrame
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Schlafli.FourSymbolStability
open Matrix
open scoped Topology
noncomputable section

abbrev Frame := Matrix (Fin 4) (Fin 4) ℝ

/-- Transform both covector slots of each symmetric principal coefficient. -/
def changeCoordinates (A : Frame) (a : Coeff) : Coeff :=
  fun l => A * (show Frame from a l) * A.transpose

theorem pencil_changeCoordinates (A : Frame) (a : Coeff) (ξ : X) :
    pencil (changeCoordinates A a) ξ = pencil a (A.transpose *ᵥ ξ) * A.transpose := by
  ext l j
  change (((A * (show Frame from a l)) * A.transpose) *ᵥ ξ) j = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (∑ k, A j k * (a l *ᵥ (A.transpose *ᵥ ξ)) k) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Under both changes of basis the quartic acquires a fixed nonzero factor and the
transpose frequency substitution. The displayed identity itself allows singular frames. -/
theorem polynomial_transformed (A B : Frame) (a : Coeff) (ξ : X) :
    polynomial (reframe B (changeCoordinates A a), ξ) =
      (B.det * A.det) * polynomial (a, A.transpose *ᵥ ξ) := by
  simp only [polynomial, pencil_reframe, pencil_changeCoordinates, Matrix.det_mul, Matrix.det_transpose]
  ring

def frequencyEquiv (A : Frame) (hA : A.det ≠ 0) : X ≃L[ℝ] X :=
  (A.transpose.toLinearEquiv' (A.transpose.invertibleOfIsUnitDet (by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hA))).toContinuousLinearEquiv

theorem frequencyEquiv_apply (A : Frame) (hA : A.det ≠ 0) (ξ : X) :
    frequencyEquiv A hA ξ = A.transpose *ᵥ ξ := rfl

/-- An identification of the four coefficient forms at the center, in arbitrary
invertible coordinate and equation frames, is enough for the moving PDE estimate. -/
theorem uniform_from_center_forms {Ω : Set X} (op : IsOpen Ω) {p : X} (hp : p ∈ Ω)
    {F : X → FourDimReconstruction.W} (hf : ContDiffOn ℝ FourDimReconstruction.ord F Ω)
    (hinv : ∀ x ∈ Ω, (FourDimReconstruction.pivot F x).det ≠ 0)
    (A B : Frame) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (center : FourDimReconstruction.principalCoefficient F p = reframe B (changeCoordinates A base))
    {K : Set X} (hK : IsCompact K) (hn : K.Nonempty) (hz : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 p, ∀ ξ ∈ K,
      δ < ‖gradient (FourDimReconstruction.principalCoefficient F x,ξ)‖ := by
  apply uniform_moving_characteristics op hp hf hinv (frequencyEquiv A hA) (mul_ne_zero hB hA)
    _ hK hn hz
  intro ξ
  rw [center, frequencyEquiv_apply, polynomial_transformed]

end
end Schlafli.FourSymbolStability
