import Schlafli.RealGauss

namespace Schlafli.CommonKernel
open Schlafli.Gauss Schlafli.RealGauss
noncomputable section

/-- Frobenius pairing. Off-diagonal entries of symmetric matrices occur twice. -/
def pair (A C : SymForm) : ℝ := ∑ i, ∑ j, A i j * C i j
def Q (k : Fin 4) : SymForm := fun i j => (form (qRows.getD k.val []) i j : ℝ)
def rawB (a : Fin 5) : SymForm := fun i j => (entry a i j : ℝ)

private theorem correlate (X : SymForm) (a : Fin 5) : pair X (B a) = scale a * pair X (rawB a) := by
  unfold pair B rawB
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private theorem q_raw (k : Fin 4) (a : Fin 5) : pair (Q k) (rawB a) = 0 := by
  have check : ∀ (l : Fin 4) (b : Fin 5),
      (∑ i : Fin 4, ∑ j : Fin 4, form (qRows.getD l.val []) i j * entry b i j) = 0 := by decide
  unfold pair Q rawB
  exact_mod_cast check k a

theorem orthogonal_B (k : Fin 4) (a : Fin 5) : pair (Q k) (B a) = 0 := by
  rw [correlate, q_raw, mul_zero]

theorem orthogonal_metric (k : Fin 4) : pair (Q k) Schlafli.metricLine = 0 := by
  have check : ∀ l : Fin 4,
      (∑ i : Fin 4, ∑ j : Fin 4, form (qRows.getD l.val []) i j * h i j) = 0 := by decide
  unfold pair Q
  simp only [metric_entry]
  exact_mod_cast check k

theorem Q_symmetric (k : Fin 4) (i j : Fin 4) : Q k i j = Q k j i := by
  unfold Q form
  have hp : upperSlot i j = upperSlot j i := by
    unfold upperSlot
    rw [Nat.min_comm i.val j.val, Nat.max_comm i.val j.val]
  rw [hp]

#print axioms orthogonal_B
#print axioms orthogonal_metric

def combination (c : Fin 4 → ℝ) : SymForm := fun i j => ∑ k, c k * Q k i j

set_option maxHeartbeats 4000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

private def tableQ : Fin 4 → Matrix (Fin 4) (Fin 4) Int := ![
  !![-2, 0, 1, -1; 0, 2, -1, 1; 1, -1, 0, 0; -1, 1, 0, 0],
  !![-2, -1, 0, -1; -1, 0, 1, 0; 0, 1, 2, 1; -1, 0, 1, 0],
  !![-2, 1, 0, 0; 1, 0, 0, -1; 0, 0, 0, 0; 0, -1, 0, 2],
  !![-100, 16, 33, -12; 16, 44, -22, 0; 33, -22, 14, 0; -12, 0, 0, 0]]

private def tableB : Fin 5 → Matrix (Fin 4) (Fin 4) Int := ![
  !![-4, 3, -5, 2; 3, -4, -1, 6; -5, -1, 1, 1; 2, 6, 1, -1],
  !![7, 0, 11, 4; 0, 7, 7, 0; 11, 7, 5, -1; 4, 0, -1, 7],
  !![4, 5, 11, -4; 5, 0, 11, 0; 11, 11, -7, 1; -4, 0, 1, -1],
  !![21, 14, 16, -5; 14, 0, 0, 0; 16, 0, 34, -4; -5, 0, -4, 7],
  !![37, 38, 0, -37; 38, 0, 0, 0; 0, 0, 114, -76; -37, 0, -76, -1]]

private theorem q_table (k i j : Fin 4) : Q k i j = ((tableQ k i j : Int) : ℝ) := by
  have e : ∀ (k i j : Fin 4), form (qRows.getD k.val []) i j = tableQ k i j := by decide
  exact congrArg (fun z : Int => (z : ℝ)) (e k i j)

private theorem b_table (k : Fin 5) (i j : Fin 4) : rawB k i j = ((tableB k i j : Int) : ℝ) := by
  have e : ∀ (k : Fin 5) (i j : Fin 4), entry k i j = tableB k i j := by decide
  exact congrArg (fun z : Int => (z : ℝ)) (e k i j)

private theorem four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem raw_zero (X : SymForm) (a : Fin 5) (hB : pair X (B a) = 0) :
    pair X (rawB a) = 0 := by
  rw [correlate] at hB
  have hw : 0 < wt a := by fin_cases a <;> decide
  have hs : 0 < scale a := Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hw) (by norm_num))
  exact (mul_eq_zero.mp hB).resolve_left hs.ne'

/-- Solve for all symmetric matrices orthogonal to the five normals and the metric.
    The coefficients are recovered from just the entries 24, 34, 44 and 13. -/
theorem exists_coefficients (X : SymForm) (hs : ∀ i j, X i j = X j i)
    (hB : ∀ a, pair X (B a) = 0) (hH : pair X Schlafli.metricLine = 0) :
    ∃ c : Fin 4 → ℝ, X = combination c := by
  have e₀ := raw_zero X 0 (hB 0)
  have e₁ := raw_zero X 1 (hB 1)
  have e₂ := raw_zero X 2 (hB 2)
  have e₃ := raw_zero X 3 (hB 3)
  have e₄ := raw_zero X 4 (hB 4)
  norm_num [pair, Fin.sum_univ_four, b_table, tableB] at e₀ e₁ e₂ e₃ e₄
  norm_num [pair, Fin.sum_univ_four, Schlafli.metricLine] at hH
  simp only [hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2] at e₀ e₁ e₂ e₃ e₄ hH
  let c₀ : ℝ := X 1 3 + X 3 3/2
  refine ⟨![c₀, X 2 3, X 3 3/2, (X 0 2-c₀)/33], ?_⟩
  ext i j
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rcases four_cases j with rfl|rfl|rfl|rfl <;>
    norm_num [combination, Fin.sum_univ_four, q_table, tableQ, c₀] <;>
    (try simp only [hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2]) <;>
    linarith only [e₀,e₁,e₂,e₃,e₄,hH]

private theorem pair_combination (c : Fin 4 → ℝ) (X : SymForm) :
    pair (combination c) X = ∑ k, c k * pair (Q k) X := by
  simp only [pair, combination, Fin.sum_univ_four]
  ring

theorem common_annihilator_iff (X : SymForm) (hs : ∀ i j, X i j = X j i) :
    ((∀ a, pair X (B a) = 0) ∧ pair X Schlafli.metricLine = 0) ↔
      ∃ c : Fin 4 → ℝ, X = combination c := by
  constructor
  · rintro ⟨hB,hH⟩; exact exists_coefficients X hs hB hH
  · rintro ⟨c,rfl⟩
    exact ⟨fun a => by simp [pair_combination, orthogonal_B],
      by simp [pair_combination, orthogonal_metric]⟩

theorem coefficients_unique {c d : Fin 4 → ℝ} (hc : combination c = combination d) : c = d := by
  have eqn (i j : Fin 4) := congrArg (fun A : SymForm => A i j) hc
  have e₁ := eqn 2 3
  have e₂ := eqn 3 3
  have e₀ := eqn 1 3
  have e₃ := eqn 0 2
  norm_num [combination, Fin.sum_univ_four, q_table, tableQ] at e₀ e₁ e₂ e₃
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> linarith only [e₀,e₁,e₂,e₃]

#print axioms common_annihilator_iff
#print axioms coefficients_unique
end
end Schlafli.CommonKernel
