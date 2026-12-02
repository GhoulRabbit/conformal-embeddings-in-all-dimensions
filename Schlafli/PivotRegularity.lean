import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

namespace Schlafli.PivotRegularity
open Matrix
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {k : WithTop ℕ∞} {Ω : Set E}

private theorem product_on {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (h : ∀ i, ContDiffOn ℝ k (f i) Ω) :
    ContDiffOn ℝ k (fun x => ∏ i ∈ s, f i x) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ k (fun _ : E => (1:ℝ)) Ω)
  | insert a s ha ih => simpa [Finset.prod_insert ha] using (h a).mul ih

theorem determinant_on (A : E → Matrix n n ℝ)
    (h : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) Ω) :
    ContDiffOn ℝ k (fun x => (A x).det) Ω := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (product_on Finset.univ (fun i x => A x (σ i) i) (fun i => h _ _))

theorem inverse_entry_on (A : E → Matrix n n ℝ)
    (h : ∀ i j, ContDiffOn ℝ k (fun x => A x i j) Ω)
    (hu : ∀ x ∈ Ω, (A x).det ≠ 0) (i j : n) :
    ContDiffOn ℝ k (fun x => (A x)⁻¹ i j) Ω := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  apply ((determinant_on A h).inv hu).mul
  apply determinant_on
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne ha]
    exact h _ _

/-- A single background chart chosen in matrix space applies simultaneously
    to arbitrarily many fields whose joint image lies in it. -/
theorem uniform_chart (A : Matrix n n ℝ) (h : IsUnit A.det) :
    ∃ W : Set (Matrix n n ℝ), IsOpen W ∧ A ∈ W ∧
      ∀ B ∈ W, |A.det| / 2 < |B.det| := by
  refine ⟨{B | |A.det|/2 < |B.det|}, ?_, ?_, fun _ hb => hb⟩
  · exact isOpen_lt continuous_const (Continuous.matrix_det continuous_id).abs
  · change |A.det|/2 < |A.det|
    exact half_lt_self (abs_pos.mpr h.ne_zero)

#print axioms inverse_entry_on
#print axioms uniform_chart
end
end Schlafli.PivotRegularity
