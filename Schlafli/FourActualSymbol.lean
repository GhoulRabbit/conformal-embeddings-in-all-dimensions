import Schlafli.CommonKernel
import Schlafli.FourReindex
import Schlafli.AuxiliarySymbol
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

namespace Schlafli.FourActualSymbol
open Schlafli.Characteristic
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
set_option linter.unnecessarySeqFocus false

/-- Symbol in the geometric annihilator basis verified by CommonKernel. -/
def symbol (x : Point ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ k, CommonKernel.Q i j k * x k

private def coefficients : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![-2, 0, 1, -1;
    0, 2, -1, 1;
    1, -1, 0, 0;
    -1, 1, 0, 0],
    !![-2, -1, 0, -1;
    -1, 0, 1, 0;
    0, 1, 2, 1;
    -1, 0, 1, 0],
    !![-2, 1, 0, 0;
    1, 0, 0, -1;
    0, 0, 0, 0;
    0, -1, 0, 2],
    !![-100, 16, 33, -12;
    16, 44, -22, 0;
    33, -22, 14, 0;
    -12, 0, 0, 0]]

private theorem coefficients_eq (a i j : Fin 4) :
    CommonKernel.Q a i j = (coefficients a i j : ℝ) := by
  have h : ∀ a i j : Fin 4,
      Gauss.form (Gauss.qRows.getD a.val []) i j = coefficients a i j := by decide
  exact congrArg (fun z : ℤ => (z : ℝ)) (h a i j)

private def explicitSymbol (x : Point ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * x 0 + x 2 + -x 3, 2 * x 1 + -x 2 + x 3, x 0 + -x 1, -x 0 + x 1;
    -2 * x 0 + -x 1 + -x 3, -x 0 + x 2, x 1 + 2 * x 2 + x 3, -x 0 + x 2;
    -2 * x 0 + x 1, x 0 + -x 3, 0, -x 1 + 2 * x 3;
    -100 * x 0 + 16 * x 1 + 33 * x 2 + -12 * x 3, 16 * x 0 + 44 * x 1 + -22 * x 2, 33 * x 0 + -22 * x 1 + 14 * x 2, -12 * x 0]

private theorem symbol_eq (x : Point ℝ) : symbol x = explicitSymbol x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symbol, coefficients_eq, coefficients, Fin.sum_univ_four, explicitSymbol,
        Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem det_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det = (-1 : ℝ)^0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1 : ℝ)^1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1 : ℝ)^2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1 : ℝ)^3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  rfl

theorem det_symbol (x : Point ℝ) : (symbol x).det = 2 * quarticValue x := by
  rw [symbol_eq, det_four]
  norm_num [explicitSymbol, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    quarticValue, total, LongQuartic.p, mon] <;> ring

theorem nonzero_coordinate_derivative (x : Point ℝ) (hx : x ≠ 0) :
    ∃ i : Fin 4, deriv (fun t => (symbol (coordLine x i t)).det) (x i) ≠ 0 := by
  obtain ⟨i, hi⟩ := Reindex.nonzero_coordinate_derivative x hx
  refine ⟨i, ?_⟩
  simp_rw [det_symbol]
  rw [deriv_const_mul_field]
  exact mul_ne_zero (by norm_num) hi

#print axioms det_symbol
#print axioms nonzero_coordinate_derivative
end
end Schlafli.FourActualSymbol
