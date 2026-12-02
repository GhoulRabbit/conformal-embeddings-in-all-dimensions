import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rank-one subtraction along a positive direction of a real positive semidefinite matrix. -/
namespace Schlafli.FourDimRankDrop

open Matrix
open scoped Matrix

variable {ι : Type*}

/-- The defect matrix with entries `S i j - h i * h j / c`. -/
noncomputable def defect (S : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ) : Matrix ι ι ℝ :=
  S - c⁻¹ • vecMulVec h h

theorem defect_apply (S : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ) (i j : ι) :
    defect S h c i j = S i j - h i * h j / c := by
  simp [defect, vecMulVec_apply, div_eq_mul_inv, mul_comm]

variable [Fintype ι]

private theorem defect_mulVec (S : Matrix ι ι ℝ) (h : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    defect S h c *ᵥ x = S *ᵥ x - ((h ⬝ᵥ x) / c) • h := by
  ext i
  rw [defect, sub_mulVec, smul_mulVec_assoc]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, vecMulVec_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Proposition 2.2. The kernel gains exactly the pivot line and the rank drops by one. -/
theorem positive_pivot (S : Matrix ι ι ℝ) (b h : ι → ℝ) (c : ℝ)
    (hS : S.PosSemidef) (hh : h = S *ᵥ b) (hc : c = h ⬝ᵥ b) (hpos : 0 < c) :
    (defect S h c).PosSemidef ∧
    LinearMap.ker (defect S h c).mulVecLin =
      LinearMap.ker S.mulVecLin ⊔ Submodule.span ℝ {b} ∧
    (defect S h c).rank + 1 = S.rank := by
  classical
  let D := defect S h c
  let t (x : ι → ℝ) := (h ⬝ᵥ x) / c
  have transS : Sᵀ = S := by
    ext i j
    exact hS.1.apply i j
  have cross (x : ι → ℝ) : b ⬝ᵥ (S *ᵥ x) = h ⬝ᵥ x := by
    calc
      _ = (b ᵥ* S) ⬝ᵥ x := dotProduct_mulVec _ _ _
      _ = (b ᵥ* Sᵀ) ⬝ᵥ x := by rw [transS]
      _ = h ⬝ᵥ x := by rw [vecMul_transpose, ← hh]
  have projected (x : ι → ℝ) : S *ᵥ (x - t x • b) = D *ᵥ x := by
    rw [mulVec_sub, mulVec_smul, ← hh]
    exact (defect_mulVec S h c x).symm
  have orthogonal (x : ι → ℝ) : b ⬝ᵥ (D *ᵥ x) = 0 := by
    rw [defect_mulVec, dotProduct_sub, cross, dotProduct_smul, dotProduct_comm b h, ← hc,
      smul_eq_mul]
    field_simp
  have hD : D.PosSemidef := by
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simp only [D, defect_apply, star_trivial]
      rw [show S j i = S i j from hS.1.apply i j, mul_comm (h j)]
    · intro x
      have hy := hS.2 (x - t x • b)
      simpa only [star_trivial, projected, sub_dotProduct, smul_dotProduct, orthogonal,
        smul_zero, sub_zero] using hy
  have hker : LinearMap.ker D.mulVecLin =
      LinearMap.ker S.mulVecLin ⊔ Submodule.span ℝ {b} := by
    apply le_antisymm
    · intro x hx
      change D *ᵥ x = 0 at hx
      exact Submodule.mem_sup.mpr ⟨x - t x • b, (projected x).trans hx, t x • b,
        Submodule.mem_span_singleton.mpr ⟨t x, rfl⟩, sub_add_cancel _ _⟩
    · apply sup_le
      · intro x hx
        change S *ᵥ x = 0 at hx
        change D *ᵥ x = 0
        have hz : h ⬝ᵥ x = 0 := by rw [← cross, hx, dotProduct_zero]
        simp [D, defect_mulVec, hx, hz]
      · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        change D *ᵥ b = 0
        simp [D, defect_mulVec, ← hh, ← hc, ne_of_gt hpos]
  have b_out : b ∉ LinearMap.ker S.mulVecLin := by
    intro hb
    change S *ᵥ b = 0 at hb
    have : c = 0 := by rw [hc, hh, hb, zero_dotProduct]
    exact (ne_of_gt hpos) this
  have hb : b ≠ 0 := by
    intro hz
    exact b_out (hz ▸ Submodule.zero_mem _)
  have disj := Submodule.disjoint_span_singleton_of_not_mem b_out
  have dimker := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker S.mulVecLin) (Submodule.span ℝ {b})
  rw [← hker, disj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hb] at dimker
  refine ⟨hD, hker, ?_⟩
  change Module.finrank ℝ (LinearMap.range D.mulVecLin) + 1 =
    Module.finrank ℝ (LinearMap.range S.mulVecLin)
  have ds := S.mulVecLin.finrank_range_add_finrank_ker
  have dd := D.mulVecLin.finrank_range_add_finrank_ker
  omega

end Schlafli.FourDimRankDrop

