import Schlafli.FourTransverseSymbol

/-! The moving coefficient forms annihilate the second-row data of normal variations. -/
namespace Schlafli.FourDimReconstruction
open Matrix
open scoped InnerProductSpace
noncomputable section
abbrev S4 := Matrix (Fin 4) (Fin 4) ℝ

private def symBasis (i j : Fin 4) : S4 :=
  fun p q => (axis i p * axis j q + axis i q * axis j p)/2

private theorem symmetric_expansion (S : S4) (hs : ∀ p q, S p q = S q p) :
    S = ∑ i, ∑ j, S i j • symBasis i j := by
  ext p q
  change S p q = (∑ i, ∑ j, S i j • symBasis i j) p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symBasis]
  simp_rw [mul_div_assoc', mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  simp [axis, Pi.single_apply, mul_ite, ite_mul, ← hs q p]

private def tensorMap (F : E → W) (x : E) : S4 →ₗ[ℝ] E where
  toFun S := reducedRows F x 0 S
  map_add' S T := by simpa using reducedRows_add F x 0 0 S T
  map_smul' t S := by simpa using reducedRows_smul F x t 0 S

/-- For every symmetric tensor the principal coefficients give the full Frobenius
contraction, with both off-diagonal entries and their correct weights. -/
theorem reducedRows_pair (F : E → W) (x : E) (S : S4) (hs : ∀ p q, S p q = S q p) (l : Fin 4) :
    reducedRows F x 0 S l = ∑ i, ∑ j, S i j * principalCoefficient F x l i j := by
  change tensorMap F x S l = _
  conv_lhs => rw [symmetric_expansion S hs]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
  rfl

/-- The tangent rows vanish on a normal/scalar variation. Eliminating its six independent
second rows annihilates the full symmetric tensor, without differentiating the variation. -/
theorem principal_pair_secondRows (F : E → W) (x : E) (u : Fin 10 → ℝ)
    (hi : (pivot F x).det ≠ 0)
    (ht : ∀ k : Fin 4, row (directional F k x) 0 ⬝ᵥ u = 0)
    (hs : ∀ i j, secondRow F x i j ⬝ᵥ u = secondRow F x j i ⬝ᵥ u) (l : Fin 4) :
    ∑ i, ∑ j, (secondRow F x i j ⬝ᵥ u) * principalCoefficient F x l i j = 0 := by
  let S : S4 := fun i j => secondRow F x i j ⬝ᵥ u
  have cols : Fin.append (0 : Fin 4 → ℝ) (fun k => S (sliceI k) (sliceJ k)) =
      (pivot F x) *ᵥ u := by
    funext k
    refine Fin.addCases (m:=4) (n:=6) (fun i => ?_) (fun j => ?_) k
    · simpa [pivot, Matrix.mulVec] using (ht i).symm
    · simp [pivot, Matrix.mulVec, S]
  rw [← reducedRows_pair F x S hs l]
  change (((remaining F x * (pivot F x)⁻¹) *ᵥ Fin.append (0 : Fin 4 → ℝ)
    (fun k => S (sliceI k) (sliceJ k))) - remaining F x *ᵥ u) l = 0
  rw [cols, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),
    Matrix.mul_one, sub_self]
  rfl

private theorem velocity_row (N : W) (t : ℝ) : velocity (row N t) = N := by
  ext i
  simp [velocity, row]

/-- The four coefficient forms annihilate both the actual metric and every normal
second fundamental form at each regular point of a smooth background. -/
theorem principal_pair_geometry {Ω : Set E} (op : IsOpen Ω) {F : E → W}
    (hF : ContDiffOn ℝ ord F Ω) {x : E} (hx : x ∈ Ω) (hi : (pivot F x).det ≠ 0) (l : Fin 4) :
    (∑ i, ∑ j, ⟪directional F i x, directional F j x⟫_ℝ * principalCoefficient F x l i j) = 0 ∧
    ∀ N : W, (∀ i, ⟪directional F i x,N⟫_ℝ = 0) →
      (∑ i, ∑ j, ⟪directional (directional F i) j x,N⟫_ℝ * principalCoefficient F x l i j) = 0 := by
  have rowVal (A N : W) (t s : ℝ) : row A t ⬝ᵥ row N s = ⟪A,N⟫_ℝ + t*s := by
    rw [row_action, velocity_row]
    simp only [row, Fin.lastCases_last]
  constructor
  · have e := principal_pair_secondRows F x (row 0 1) hi (fun i => by simp [rowVal])
      (fun i j => by simp [secondRow, rowVal, real_inner_comm (directional F i x) (directional F j x)]) l
    simpa [secondRow, rowVal] using e
  · intro N hN
    have e := principal_pair_secondRows F x (row N 0) hi (fun i => by simp [rowVal, hN])
      (fun i j => by simp [secondRow, rowVal, mixed op hF hx i j]) l
    simpa [secondRow, rowVal] using e

end
end Schlafli.FourDimReconstruction
