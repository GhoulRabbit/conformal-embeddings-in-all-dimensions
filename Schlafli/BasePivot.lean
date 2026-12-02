import Schlafli.RealGauss
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Schlafli.BasePivot
open Matrix
noncomputable section

private def rowI : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
private def rowJ : Fin 6 → Fin 3 := ![0,1,2,1,2,2]

private def slot (v : Fin 6 → ℝ) (i j : Fin 3) :=
  (∑ t : Fin 5, v t.castSucc * RealGauss.B t i.castSucc j.castSucc) +
    v (Fin.last 5) * metricLine i.castSucc j.castSucc

def flagMatrix : Matrix (Fin 6) (Fin 6) ℝ := fun k =>
  Fin.lastCases (metricLine (rowI k).castSucc (rowJ k).castSucc)
    (fun t => RealGauss.B t (rowI k).castSucc (rowJ k).castSucc)

private theorem slot_symm (v : Fin 6 → ℝ) (i j : Fin 3) : slot v i j = slot v j i := by
  have g : metricLine i.castSucc j.castSucc = metricLine j.castSucc i.castSucc := by
    fin_cases i <;> fin_cases j <;> rfl
  unfold slot
  simp only [g]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [RealGauss.B_symm t i.castSucc j.castSucc]

private theorem flag_apply (v : Fin 6 → ℝ) (k : Fin 6) :
    (flagMatrix *ᵥ v) k = slot v (rowI k) (rowJ k) := by
  change (∑ t : Fin 6, flagMatrix k t * v t) = _
  rw [Fin.sum_univ_castSucc]
  simp only [flagMatrix, slot, Fin.lastCases_castSucc, Fin.lastCases_last]
  simp only [mul_comm]

private theorem flag_kernel (v : Fin 6 → ℝ) (hv : flagMatrix *ᵥ v = 0) : v = 0 := by
  have rows (k : Fin 6) : slot v (rowI k) (rowJ k) = 0 := by
    rw [← flag_apply, hv]; rfl
  have h123 (i j : Fin 3) : slot v i j = 0 := by
    have h0 := rows 0
    have h1 := rows 1
    have h2 := rows 2
    have h3 := rows 3
    have h4 := rows 4
    have h5 := rows 5
    change slot v 0 0 = 0 at h0
    change slot v 0 1 = 0 at h1
    change slot v 0 2 = 0 at h2
    change slot v 1 1 = 0 at h3
    change slot v 1 2 = 0 at h4
    change slot v 2 2 = 0 at h5
    fin_cases i <;> fin_cases j <;> assumption
  obtain ⟨hc,hb⟩ := RealGauss.flag_separates (fun t => v t.castSucc) (v (Fin.last 5)) h123
  funext k
  exact Fin.lastCases hb (fun t => hc t) k

theorem flag_unit : IsUnit flagMatrix.det := by
  apply flagMatrix.isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply sub_eq_zero.mp
  apply flag_kernel
  rw [Matrix.mulVec_sub, huv, sub_self]

theorem pivot_unit {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G : Matrix ι ι ℝ) (S : Matrix κ κ ℝ) (C : Matrix κ ι ℝ)
    (hG : IsUnit G.det) (hS : IsUnit S.det) :
    IsUnit (Matrix.fromBlocks G 0 C S).det := by
  rw [Matrix.det_fromBlocks_zero₁₂]
  exact hG.mul hS

opaque tangent_unit : IsUnit metricLine.det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt metricLine_posDef.det_pos)

/-- Coordinates in the tangent basis of the reference make the first block its
    Gram metric; tangential components of the second derivatives are free. -/
theorem ten_row_pivot (C : Matrix (Fin 6) (Fin 4) ℝ) :
    IsUnit (Matrix.fromBlocks metricLine 0 C flagMatrix).det :=
  pivot_unit metricLine flagMatrix C tangent_unit flag_unit

#print axioms ten_row_pivot
end
end Schlafli.BasePivot
