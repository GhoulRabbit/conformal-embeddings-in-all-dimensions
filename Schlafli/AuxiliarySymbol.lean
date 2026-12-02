import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Principal determinant of the 13-component auxiliary system. -/
set_option maxRecDepth 12000
namespace Schlafli.AuxiliarySymbol

def radiusSq (a b c d : ℝ) : ℝ := a^2 + b^2 + c^2 + d^2

def quaternionLeft (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

theorem quaternion_det (a b c d : ℝ) :
    (quaternionLeft a b c d).det = (radiusSq a b c d)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  change
    (-1 : ℝ)^0 * a * (a*a*a - a*(-b)*b - (-d)*d*a + (-d)*(-b)*(-c) + c*d*b - c*a*(-c)) +
    (-1)^1 * (-b) * (b*a*a - b*(-b)*b - (-d)*c*a + (-d)*(-b)*d + c*c*b - c*a*d) +
    (-1)^2 * (-c) * (b*d*a - b*(-b)*(-c) - a*c*a + a*(-b)*d + c*c*(-c) - c*d*d) +
    (-1)^3 * (-d) * (b*d*b - b*a*(-c) - a*c*b + a*a*d + (-d)*c*(-c) - (-d)*d*d) =
    (a^2+b^2+c^2+d^2)^2
  ring

private theorem block_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (r : ℝ) (C : Matrix κ ι ℝ)
    (M E : Matrix κ κ ℝ) :
    (Matrix.fromBlocks (r • (1 : Matrix ι ι ℝ)) 0 C (-(M * E))).det =
      r^(Fintype.card ι) * ((-1)^(Fintype.card κ) * (M.det * E.det)) := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
      Matrix.det_neg, Matrix.det_mul]

theorem bordered_det {ι : Type*} [Fintype ι] [DecidableEq ι] (dim : Fintype.card ι = 9)
    (a b c d : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (C : Matrix (Fin 4) ι ℝ) :
    (Matrix.fromBlocks (radiusSq a b c d • (1 : Matrix ι ι ℝ)) 0 C
      (-(M * quaternionLeft a b c d))).det = (radiusSq a b c d)^11 * M.det := by
  have combine (r p : ℝ) : r^9 * ((-1)^4 * (p * r^2)) = r^11 * p := by ring
  rw [block_factor, dim, Fintype.card_fin, quaternion_det]
  exact combine _ _

/-- A smooth nonzero scalar factor preserves the simple characteristic at a zero. -/
theorem regular_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p h : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x)
    (hh : DifferentiableAt ℝ h x) (hx : p x = 0) (hne : h x ≠ 0)
    (hreg : fderiv ℝ p x ≠ 0) :
    fderiv ℝ (fun y => h y * p y) x ≠ 0 := by
  rw [(hh.hasFDerivAt.mul hp.hasFDerivAt).fderiv, hx, zero_smul, add_zero]
  exact smul_ne_zero hne hreg

#print axioms bordered_det
#print axioms regular_product
end Schlafli.AuxiliarySymbol
