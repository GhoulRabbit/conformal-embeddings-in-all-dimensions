import Schlafli.FourActualSymbol

/-! The complex coordinate derivatives of the normalized determinant used in
the four-dimensional conformal embedding construction. The arithmetic
certificate and its reindexing are imported from the original proof. -/
namespace Conformal49.ComplexQuartic
open Schlafli Schlafli.Characteristic LongQuartic
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unnecessarySeqFocus false
def coordinateLine (x : Point ℂ) (i : Fin 4) (t : ℂ) : Point ℂ :=
  match i.val with
  | 0 => ![t,x 1,x 2,x 3]
  | 1 => ![x 0,t,x 2,x 3]
  | 2 => ![x 0,x 1,t,x 3]
  | _ => ![x 0,x 1,x 2,t]

private theorem mon_d (x : Point ℂ) (i : Fin 4) (e : Mono) :
    HasDerivAt (fun t => mon (coordinateLine x i t) e)
      ((exponent e i : ℂ) * mon x (predAt e i)) (x i) := by
  fin_cases i
  · simpa [mon,coordinateLine,exponent,predAt,mul_assoc] using
      ((((hasDerivAt_pow e.x (x 0)).mul_const (x 1^e.y)).mul_const (x 2^e.z)).mul_const (x 3^e.w))
  · convert ((((hasDerivAt_pow e.y (x 1)).const_mul (x 0^e.x)).mul_const (x 2^e.z)).mul_const (x 3^e.w)) using 1 <;>
       simp [mon,coordinateLine,exponent,predAt] <;> ring
  · convert (((hasDerivAt_pow e.z (x 2)).const_mul (x 0^e.x*x 1^e.y)).mul_const (x 3^e.w)) using 1 <;>
       simp [mon,coordinateLine,exponent,predAt] <;> ring
  · convert ((hasDerivAt_pow e.w (x 3)).const_mul (x 0^e.x*x 1^e.y*x 2^e.z)) using 1 <;>
       simp [mon,coordinateLine,exponent,predAt] <;> ring

noncomputable def value (x : Point ℂ) : ℂ := total p (fun ec => (ec.2 : ℂ) * mon x ec.1)

private theorem list_deriv (x : Point ℂ) (i : Fin 4) (l : List (Mono × Int)) :
    HasDerivAt (fun t => total l (fun ec => (ec.2 : ℂ) * mon (coordinateLine x i t) ec.1))
      (total (l.filterMap fun (e,c) =>
        if exponent e i > 0 then some (predAt e i, (exponent e i : Int) * c) else none)
        (fun ec => (ec.2 : ℂ) * mon x ec.1)) (x i) := by
  induction l with
  | nil => simpa [total] using (hasDerivAt_const (x i) (0:ℂ))
  | cons hd l ih =>
    rcases hd with ⟨e,c⟩
    have a := HasDerivAt.add (HasDerivAt.const_mul (c : ℂ) (mon_d x i e)) ih
    by_cases hp : exponent e i > 0
    · convert a using 1 <;> simp [total,hp,List.filterMap_cons] <;> ring
    · have he : exponent e i = 0 := Nat.eq_zero_of_not_pos hp
      simpa [total,hp,he,List.filterMap_cons] using a

theorem coordinate_derivative (x : Point ℂ) (i : Fin 4) :
    deriv (fun t => value (coordinateLine x i t)) (x i) = formalPartial x i :=
  (list_deriv x i p).deriv


/-- Symbol in the geometric annihilator basis verified by CommonKernel. -/
def symbol (x : Point ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => ∑ k, (Gauss.form (Gauss.qRows.getD i.val []) j k : ℂ) * x k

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
    (Gauss.form (Gauss.qRows.getD a.val []) i j : ℂ) = (coefficients a i j : ℂ) := by
  have h : ∀ a i j : Fin 4,
      Gauss.form (Gauss.qRows.getD a.val []) i j = coefficients a i j := by decide
  exact congrArg (fun z : ℤ => (z : ℂ)) (h a i j)

private def explicitSymbol (x : Point ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-2 * x 0 + x 2 + -x 3, 2 * x 1 + -x 2 + x 3, x 0 + -x 1, -x 0 + x 1;
    -2 * x 0 + -x 1 + -x 3, -x 0 + x 2, x 1 + 2 * x 2 + x 3, -x 0 + x 2;
    -2 * x 0 + x 1, x 0 + -x 3, 0, -x 1 + 2 * x 3;
    -100 * x 0 + 16 * x 1 + 33 * x 2 + -12 * x 3, 16 * x 0 + 44 * x 1 + -22 * x 2, 33 * x 0 + -22 * x 1 + 14 * x 2, -12 * x 0]

private theorem symbol_eq (x : Point ℂ) : symbol x = explicitSymbol x := by
  ext i j
  simp only [symbol, coefficients_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [symbol, coefficients_eq, coefficients, Fin.sum_univ_four, explicitSymbol,
        Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem det_four (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det = (-1 : ℂ)^0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1 : ℂ)^1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1 : ℂ)^2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1 : ℂ)^3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  rfl

theorem det_symbol (x : Point ℂ) : (symbol x).det = 2 * value x := by
  rw [symbol_eq, det_four]
  norm_num [explicitSymbol, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three,
    value, total, LongQuartic.p, mon] <;> ring


/-- The normalized geometric determinant on complex covectors. -/
def normalizedDet (x : Point ℂ) : ℂ := (symbol x).det / 2

theorem normalized_eq (x : Point ℂ) : normalizedDet x = value x := by
  rw [normalizedDet, det_symbol]
  ring

theorem at_e4 : normalizedDet ![0, 0, 0, 1] = 12 := by
  rw [normalized_eq]
  norm_num [value, total, p, mon, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three]

theorem regular (x : Point ℂ) (hx : x ≠ 0) :
    ∃ i : Fin 4, deriv (fun t => normalizedDet (coordinateLine x i t)) (x i) ≠ 0 := by
  by_contra! h
  apply hx
  apply Reindex.four_common_zero
  intro i hi
  have hi' : i < 4 := by simp [vars] at hi; omega
  simpa only [normalized_eq, coordinate_derivative] using h ⟨i,hi'⟩

#print axioms normalized_eq
#print axioms at_e4
#print axioms regular
end
end Conformal49.ComplexQuartic