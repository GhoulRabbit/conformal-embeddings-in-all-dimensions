import Schlafli.FourPencilCoordinates

namespace Schlafli.FourDimReconstruction
open Matrix
noncomputable section

/-- In the transverse covector the actual first-order symbol is independent of
the background. The three tangential amplitudes are multiplied by -1/2 and the
remaining amplitude by -1. -/
theorem transverse_symbol (F : E → W) (x v : E) (i : Fin 4) :
    reducedSymbol F x (axis 3) v i = if i = 3 then -v i else -(v i)/2 := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := fun p q => (v p * axis 3 q + v q * axis 3 p)/2
  have slices (k : Fin 6) : sliceI k ≠ 3 ∧ sliceJ k ≠ 3 := by fin_cases k <;> decide
  have hzero : Fin.append (0 : Fin 4 → ℝ) (fun k => S (sliceI k) (sliceJ k)) = (0 : Fin 10 → ℝ) := by
    funext k
    refine Fin.addCases (m:=4) (n:=6) (fun i => ?_) (fun j => ?_) k
    · simp
    · simp [S, axis, Pi.single_apply, (slices j).1, (slices j).2]
  change ((remaining F x * (pivot F x)⁻¹) *ᵥ
    Fin.append (0 : Fin 4 → ℝ) (fun k => S (sliceI k) (sliceJ k)) - (fun j => S j 3)) i = _
  rw [hzero, Matrix.mulVec_zero, zero_sub]
  by_cases hi : i = 3
  · subst i
    simp [S, axis]
  · simp [S, axis, Pi.single_apply, hi, neg_div]

theorem transverse_symbol_injective (F : E → W) (x : E) :
    Function.Injective (reducedSymbol F x (axis 3)) := by
  intro u v huv
  funext i
  have e := congrFun huv i
  rw [transverse_symbol, transverse_symbol] at e
  split_ifs at e <;> linarith

/-- The four actual symmetric coefficient forms are linearly independent at every point:
testing a row combination in the transverse column recovers each row coefficient. -/
theorem principal_forms_independent (F : E → W) (x : E) (c : E)
    (hz : ∀ i j, (∑ l, c l * principalCoefficient F x l i j) = 0) : c = 0 := by
  funext i
  have h := hz i 3
  have factor (l : Fin 4) : principalCoefficient F x l i 3 =
      if l = i then (if i = 3 then (-1:ℝ) else -1/2) else 0 := by
    unfold principalCoefficient
    rw [transverse_symbol]
    by_cases hl : l = i
    · subst l; by_cases hi : i = 3 <;> simp [axis, Pi.single_apply, hi]
    · simp [axis, Pi.single_apply, hl]
  simp_rw [factor] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  by_cases hi : i = 3
  · subst i; simpa using h
  · simpa [hi] using h

end
end Schlafli.FourDimReconstruction
