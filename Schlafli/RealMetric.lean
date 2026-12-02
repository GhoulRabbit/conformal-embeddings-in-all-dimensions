import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Schlafli

/-- A positive metric line in the rational Gram span, interpreted over the reals. -/
def metricLine : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3, 2, 0, 1; 2, 4, 0, 0; 0, 0, 6, 0; 1, 0, 0, 1]

theorem metricLine_posDef : metricLine.PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [metricLine, Matrix.conjTranspose_apply]
  · intro x hx
    have decomp :
        dotProduct (star x) (metricLine.mulVec x) =
          (x 0)^2 + (x 0 + 2*x 1)^2 + (x 0 + x 3)^2 + 6*(x 2)^2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, metricLine]
      ring
    rw [decomp]
    by_contra h
    have hle := le_of_not_gt h
    have s₀ := sq_nonneg (x 0)
    have s₁ := sq_nonneg (x 0 + 2*x 1)
    have s₂ := sq_nonneg (x 2)
    have s₃ := sq_nonneg (x 0 + x 3)
    have h₀ : (x 0)^2 = 0 := by linarith
    have h₁ : (x 0 + 2*x 1)^2 = 0 := by linarith
    have h₂ : (x 2)^2 = 0 := by linarith
    have h₃ : (x 0 + x 3)^2 = 0 := by linarith
    have v₀ := sq_eq_zero_iff.mp h₀
    have v₁ := sq_eq_zero_iff.mp h₁
    have v₂ := sq_eq_zero_iff.mp h₂
    have v₃ := sq_eq_zero_iff.mp h₃
    have b₁ : x 1 = 0 := by linarith only [v₀, v₁]
    have b₃ : x 3 = 0 := by linarith only [v₀, v₃]
    apply hx
    funext i
    fin_cases i
    · exact v₀
    · exact b₁
    · exact v₂
    · exact b₃

#print axioms metricLine_posDef

end Schlafli
