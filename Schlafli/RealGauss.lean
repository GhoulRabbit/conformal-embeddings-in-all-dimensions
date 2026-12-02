import Schlafli.GaussCertificate
import Schlafli.RealMetric
import Mathlib.Data.Real.Sqrt

namespace Schlafli.RealGauss
open Schlafli.Gauss
noncomputable section

abbrev SymForm := Matrix (Fin 4) (Fin 4) ℝ
def row : Fin 5 → List Int := ![r₁, r₂, r₃, r₄, r₅]
def wt : Fin 5 → Int := ![5852, 1672, 4788, 627, 63]
def entry (a : Fin 5) (i j : Fin 4) := form (row a) i j
def scale (a : Fin 5) : ℝ := Real.sqrt ((wt a : ℝ) / 17556)
def B (a : Fin 5) : SymForm := fun i j => scale a * (entry a i j : ℝ)

private theorem weights_pos (a : Fin 5) : 0 < wt a := by fin_cases a <;> decide

theorem scale_sq (a : Fin 5) : scale a ^ 2 = (wt a : ℝ) / 17556 := by
  apply Real.sq_sqrt
  have hp : (0 : ℝ) < wt a := by exact_mod_cast weights_pos a
  exact div_nonneg hp.le (by norm_num)

theorem B_symm (a : Fin 5) (i j : Fin 4) : B a i j = B a j i := by
  have hs : upperSlot i j = upperSlot j i := by
    unfold upperSlot
    rw [Nat.min_comm i.val j.val, Nat.max_comm i.val j.val]
  simp only [B, entry, form, hs]

private theorem integral_gram (i j k l : Fin 4) :
    (∑ a : Fin 5, wt a * entry a i j * entry a k l) = 462 * d38 i j k l := by
  rw [five_squares]
  simp [Fin.sum_univ_succ, wt, entry, row, weightedRows]

theorem real_gram (i j k l : Fin 4) :
    (∑ a : Fin 5, B a i j * B a k l) = (d38 i j k l : ℝ) / 38 := by
  calc
    _ = ∑ a : Fin 5, (((wt a * entry a i j * entry a k l : Int) : ℝ) / 17556) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold B
      push_cast
      rw [show scale a * (entry a i j : ℝ) * (scale a * (entry a k l : ℝ)) =
            (scale a)^2 * (entry a i j : ℝ) * (entry a k l : ℝ) by ring, scale_sq]
      ring
    _ = ((∑ a : Fin 5, wt a * entry a i j * entry a k l : Int) : ℝ) / 17556 := by
      rw [← Finset.sum_div, Int.cast_sum]
    _ = _ := by rw [integral_gram]; push_cast; ring

theorem metric_entry (i j : Fin 4) : Schlafli.metricLine i j = (h i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [Schlafli.metricLine, h, vec]

/-- Five real second fundamental forms and their single positive metric line.
Their Euclidean normal Gram pairing has the prescribed Gauss curvature. -/
theorem five_normal_datum :
    ∃ normals : Fin 5 → SymForm,
      Schlafli.metricLine.PosDef ∧
      (∀ a i j, normals a i j = normals a j i) ∧
      ∀ i j k l,
        (∑ a : Fin 5, (normals a i k * normals a j l - normals a i l * normals a j k)) =
          (-3 / 2 : ℝ) * (Schlafli.metricLine i k * Schlafli.metricLine j l -
                          Schlafli.metricLine i l * Schlafli.metricLine j k) := by
  refine ⟨B, Schlafli.metricLine_posDef, B_symm, ?_⟩
  intro i j k l
  rw [Finset.sum_sub_distrib, real_gram, real_gram]
  simp only [metric_entry]
  have z : (d38 i k j l : ℝ) - (d38 i l j k : ℝ) =
      -57 * ((h i k : ℝ) * (h j l : ℝ) - (h i l : ℝ) * (h j k : ℝ)) := by
    exact_mod_cast gauss i j k l
  linarith only [z]

#print axioms real_gram
#print axioms five_normal_datum

/-- The restriction of the five normal forms together with the metric to
the first three coordinate vectors is linearly independent over the reals.
Written as uniqueness of coefficients to make the six coordinates explicit. -/
theorem flag_separates (c : Fin 5 → ℝ) (b : ℝ)
    (hz : ∀ i j : Fin 3,
      (∑ a : Fin 5, c a * B a i.castSucc j.castSucc) +
        b * Schlafli.metricLine i.castSucc j.castSucc = 0) :
    (∀ a, c a = 0) ∧ b = 0 := by
  let d (a : Fin 5) := c a * scale a
  have hs (i j : Fin 3) :
      (∑ a : Fin 5, d a * (entry a i.castSucc j.castSucc : ℝ)) +
        b * (h i.castSucc j.castSucc : ℝ) = 0 := by
    rw [← metric_entry]
    simpa only [d, B, mul_assoc] using hz i j
  have e₁ := hs 0 0
  have e₂ := hs 0 1
  have e₃ := hs 0 2
  have e₄ := hs 1 1
  have e₅ := hs 1 2
  have e₆ := hs 2 2
  norm_num [Fin.sum_univ_succ, entry, row, form, upperSlot, h, vec,
    r₁, r₂, r₃, r₄, r₅, Fin.castSucc] at e₁ e₂ e₃ e₄ e₅ e₆
  simp only [show (2 : Fin 4).succ = (3 : Fin 5) by decide,
             show (2 : Fin 3).succ.succ = (4 : Fin 5) by decide] at e₁ e₂ e₃ e₆
  constructor
  · intro a
    have hd : d a = 0 := by
      fin_cases a <;> first
        | change d 0 = 0; linarith only [e₁,e₂,e₃,e₄,e₅,e₆]
        | change d 1 = 0; linarith only [e₁,e₂,e₃,e₄,e₅,e₆]
        | change d 2 = 0; linarith only [e₁,e₂,e₃,e₄,e₅,e₆]
        | change d 3 = 0; linarith only [e₁,e₂,e₃,e₄,e₅,e₆]
        | change d 4 = 0; linarith only [e₁,e₂,e₃,e₄,e₅,e₆]
    have hp : (0 : ℝ) < wt a := by exact_mod_cast weights_pos a
    have hspos : 0 < scale a :=
      Real.sqrt_pos.2 (div_pos hp (by norm_num))
    exact (mul_eq_zero.mp hd).resolve_right hspos.ne'
  · linarith only [e₁,e₂,e₃,e₄,e₅,e₆]

#print axioms flag_separates

end
end Schlafli.RealGauss
