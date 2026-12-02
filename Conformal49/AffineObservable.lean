import Conformal49.FiniteJetProducts

/-! Pointwise finite derivatives of a linear observation of a map after a
linear change of coordinates, with an additional linear term. -/
namespace Conformal49.AffineObservable
open Set PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem bounds_linear (Q : X →L[ℝ] W) (L : X →L[ℝ] Y) (R : Z →L[ℝ] W) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (V : Set Y), IsOpen V → ∀ h : Y → Z, ContDiffOn ℝ ∞ h V →
      ∀ x : X, L x ∈ V → ‖x‖ ≤ M → (∀ k ≤ n, ‖iteratedFDeriv ℝ k h (L x)‖ ≤ M) →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun u => Q u + R (h (L u))) x‖ ≤ C*M := by
  let B := max 1 ‖L‖
  have b1 : 1 ≤ B := le_max_left ..
  refine ⟨‖Q‖+‖R‖*B^n,by have := zero_le_one.trans b1; positivity,?_⟩
  intro M m1 V vo h sh x hit size jh k hk
  have hM := zero_le_one.trans m1
  let A := ‖Q‖*M
  have qj : JetsOn ({x} : Set X) Q n A := FiniteJetProducts.linear Q n (le_mul_of_one_le_right Q.opNorm_nonneg m1) (by
    intro y hy; rw [mem_singleton_iff.mp hy]
    exact (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_left size Q.opNorm_nonneg))
  have yh := sh.contDiffAt (vo.mem_nhds hit)
  have order : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have smooth : ContDiffAt ℝ ∞ (h ∘ L) x := yh.comp x L.contDiff.contDiffAt
  have hh := InverseJetBounds.pull_linear vo sh L k hit
  have pp : ‖L‖^k ≤ B^n := (pow_le_pow_left₀ L.opNorm_nonneg (le_max_right ..) _).trans (pow_le_pow_right₀ b1 hk)
  have hh' := hh.trans (mul_le_mul (jh k hk) pp (pow_nonneg L.opNorm_nonneg _) hM)
  change ‖iteratedFDeriv ℝ k (fun u => Q u+(R ∘ (h ∘ L)) u) x‖ ≤ _
  rw [iteratedFDeriv_add_apply' (Q.contDiff.contDiffAt.of_le order) ((R.contDiff.contDiffAt.comp x smooth).of_le order),
    R.iteratedFDeriv_comp_left smooth order]
  apply (norm_add_le ..).trans ((add_le_add (qj k hk x (mem_singleton x))
    ((R.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left hh' R.opNorm_nonneg))).trans_eq ?_)
  dsimp only [A]; ring

theorem bounds (Q : X →L[ℝ] W) (L : X →L[ℝ] Y) (R : Z →L[ℝ] W) (n : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Set Y), IsOpen V → ∀ h : Y → Z, ContDiffOn ℝ ∞ h V →
      ∀ x : X, L x ∈ V → ‖x‖ ≤ M → (∀ k ≤ n, ‖iteratedFDeriv ℝ k h (L x)‖ ≤ M) →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun u => Q u + R (h (L u))) x‖ ≤ C := by
  obtain ⟨C,cn,est⟩ := bounds_linear Q L R n
  let M₁ := max 1 M
  have h1 : 1 ≤ M₁ := le_max_left ..
  have mM : M ≤ M₁ := le_max_right ..
  refine ⟨C*M₁,mul_nonneg cn (hM.trans mM),?_⟩
  intro V vo h sh x hx xs bd
  exact est _ h1 V vo h sh x hx (xs.trans mM) (fun k hk => (bd k hk).trans mM)

end
end Conformal49.AffineObservable
