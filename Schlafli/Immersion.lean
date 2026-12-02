import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

namespace Schlafli.Immersion

variable {m n : Nat}

/-- The coordinate statement of the project really imposes immersion:
    equality of the two bilinear forms with positive factor kills no
    nonzero tangent vector. Applies in particular to source 4, target 9. -/
theorem injective_of_conformal_pairing
    (D : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (g : Matrix (Fin m) (Fin m) ℝ)
    (hg : g.PosDef) (a : ℝ) (ha : 0 < a)
    (hpair : ∀ v w : Fin m → ℝ, (∑ i, (D v) i * (D w) i) =
      a * ∑ i, ∑ j, g i j * v i * w j) : Function.Injective D := by
  intro x y heq
  by_contra hne
  let z := x-y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hDz : D z = 0 := by simp [z, map_sub, heq]
  have hsum : dotProduct (star z) (g.mulVec z) =
      ∑ i, ∑ j, g i j * z i * z j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpos := hg.2 z hz
  rw [hsum] at hpos
  have h := hpair z z
  rw [hDz] at h
  simpa using (show False from (mul_pos ha hpos).ne' (by simpa using h.symm))

#print axioms injective_of_conformal_pairing
end Schlafli.Immersion
