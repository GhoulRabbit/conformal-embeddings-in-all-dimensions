import Schlafli.AuxiliarySymbol
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Schlafli.FourConformalSymbol

open Matrix AuxiliarySymbol
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ten upper equations include the conformal scalar as well as all nine coordinates. -/
def symbol (a b c d : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (C : Matrix (Fin 4) ι ℝ) : Matrix (ι ⊕ Fin 4) (ι ⊕ Fin 4) ℝ :=
  fromBlocks (radiusSq a b c d • (1 : Matrix ι ι ℝ)) 0 C
    (-(M * quaternionLeft a b c d))

private theorem block_formula {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (r : ℝ) (C : Matrix κ ι ℝ) (M E : Matrix κ κ ℝ) :
    (fromBlocks (r • (1 : Matrix ι ι ℝ)) 0 C (-(M*E))).det =
      r^(Fintype.card ι) * ((-1)^(Fintype.card κ) * (M.det * E.det)) := by
  rw [det_fromBlocks_zero₁₂, det_smul, det_one, mul_one, det_neg, det_mul]

set_option maxRecDepth 12000 in
theorem det_symbol (a b c d : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (C : Matrix (Fin 4) ι ℝ) (dim : Fintype.card ι = 10) :
    (symbol a b c d M C).det = (radiusSq a b c d)^12 * M.det := by
  have scalar (r u : ℝ) : r^10 * ((-1)^4 * (u*r^2)) = r^12*u := by ring
  unfold symbol
  rw [block_formula, dim, Fintype.card_fin, quaternion_det]
  exact scalar _ _

/-- Including characteristic points: only the zero covector is excluded. -/
theorem normalized_adjugate (a b c d : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (C : Matrix (Fin 4) ι ℝ) (dim : Fintype.card ι = 10) (hz : 0 < radiusSq a b c d) :
    let r := Real.sqrt (radiusSq a b c d)
    let A := symbol a b c d M C
    (r^27)⁻¹ • A.adjugate * A = (M.det / r^3) • (1 : Matrix (ι ⊕ Fin 4) (ι ⊕ Fin 4) ℝ) := by
  dsimp only
  rw [smul_mul_assoc, adjugate_mul, det_symbol a b c d M C dim, smul_smul]
  congr 1
  rw [← Real.sq_sqrt hz.le]
  set r := Real.sqrt (radiusSq a b c d)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  rw [Real.sqrt_sq (le_of_lt (Real.sqrt_pos.mpr hz))]
  field_simp
  ring

end
end Schlafli.FourConformalSymbol
