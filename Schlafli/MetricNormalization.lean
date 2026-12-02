import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Schlafli.MetricNormalization

open Matrix
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℝ

/-- Linear coordinates given by the inverse real positive square root. -/
theorem exists_normalizing_matrix (A : Mat n) (hA : A.PosDef) :
    ∃ T : Mat n, IsUnit T ∧ T.transpose * A * T = 1 := by
  let S := hA.posSemidef.sqrt
  have hsq : S ^ 2 = A := hA.posSemidef.sq_sqrt
  have hunit : IsUnit S := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (hsq.symm ▸ hA.isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hunit
  have hsym : S.transpose = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef.posSemidef_sqrt.isHermitian.eq
  refine ⟨S⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hunit, ?_⟩
  rw [Matrix.transpose_nonsing_inv, hsym, ← hsq, pow_two,
    Matrix.nonsing_inv_mul_cancel_left S S hd, Matrix.mul_nonsing_inv S hd]

noncomputable def chart (p : n → ℝ) (T : Mat n) (x : n → ℝ) := p + T.mulVec x

/-- The invertible linear part of the coordinate chart. -/
noncomputable def coordinateEquiv (T : Mat n) (hT : IsUnit T) :
    (n → ℝ) ≃ₗ[ℝ] (n → ℝ) := T.toLinearEquiv' hT.invertible

@[simp] theorem coordinateEquiv_apply (T : Mat n) (hT : IsUnit T) (x : n → ℝ) :
    coordinateEquiv T hT x = T.mulVec x := rfl

noncomputable def pullback (g : (n → ℝ) → Mat n) (p : n → ℝ) (T : Mat n) (x : n → ℝ) :=
  T.transpose * g (chart p T x) * T

omit [DecidableEq n] in
theorem chart_smooth (p : n → ℝ) (T : Mat n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (chart p T) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ k (fun x : n → ℝ => p i + ∑ j, T i j * x j)
  exact contDiff_const.add (ContDiff.sum (fun j _ =>
    contDiff_const.mul (contDiff_apply ℝ ℝ j)))

omit [DecidableEq n] in
theorem pullback_smooth {g : (n → ℝ) → Mat n} {Ω : Set (n → ℝ)} (p : n → ℝ)
    (T : Mat n) {k : WithTop ℕ∞} (hg : ∀ i j, ContDiffOn ℝ k (fun x => g x i j) Ω)
    (i j : n) : ContDiffOn ℝ k (fun x => pullback g p T x i j) ((chart p T) ⁻¹' Ω) := by
  unfold pullback
  simp only [Matrix.mul_apply]
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro b _
  exact contDiffOn_const.mul ((hg b a).comp (chart_smooth p T).contDiffOn (fun _ hx => hx))

/-- A local smooth positive definite metric in true affine coordinates, on the
open preimage of its chart. The coordinates send the origin exactly to p. -/
theorem normalize_metric {g : (n → ℝ) → Mat n} {Ω : Set (n → ℝ)} (hΩ : IsOpen Ω)
    (p : n → ℝ) (hp : p ∈ Ω) {k : WithTop ℕ∞}
    (hsm : ∀ i j, ContDiffOn ℝ k (fun x => g x i j) Ω)
    (hg : ∀ x ∈ Ω, (g x).PosDef) :
    ∃ T : Mat n, IsUnit T ∧ chart p T 0 = p ∧
      IsOpen ((chart p T) ⁻¹' Ω) ∧ (0 : n → ℝ) ∈ (chart p T) ⁻¹' Ω ∧
      pullback g p T 0 = 1 ∧
      (∀ x ∈ (chart p T) ⁻¹' Ω, (pullback g p T x).PosDef) ∧
      ∀ i j, ContDiffOn ℝ k (fun x => pullback g p T x i j) ((chart p T) ⁻¹' Ω) := by
  obtain ⟨T,hT,hcong⟩ := exists_normalizing_matrix (g p) (hg p hp)
  have hz : chart p T 0 = p := by simp [chart]
  refine ⟨T,hT,hz,hΩ.preimage ((chart_smooth p T (k := 1)).continuous),
    (show chart p T 0 ∈ Ω by rwa [hz]), ?_, ?_, pullback_smooth p T hsm⟩
  · simpa only [pullback,hz] using hcong
  · intro x hx
    have h := (hg (chart p T x) hx).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr hT)
    simpa only [pullback, Matrix.conjTranspose_eq_transpose_of_trivial] using h

#print axioms exists_normalizing_matrix
#print axioms coordinateEquiv_apply
#print axioms normalize_metric
end Schlafli.MetricNormalization
