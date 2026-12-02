import Conformal49.InverseJetBounds
import Conformal49.PhysicalJetBounds

/-! Uniform finite-order estimates on open sets for composition and inversion;
outer derivatives only have to be controlled at the actual image points. -/
namespace Conformal49.FiniteJetCalculus
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem compose {U : Set X} {V : Set Y} (uo : IsOpen U) (vo : IsOpen V)
    {f : Y → Z} {g : X → Y} (sf : ContDiffOn ℝ ∞ f V) (sg : ContDiffOn ℝ ∞ g U)
    (sub : MapsTo g U V) (n : ℕ) {A B : ℝ} (an : 0 ≤ A) (b1 : 1 ≤ B)
    (outer : ∀ p ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g p)‖ ≤ A) (inner : JetsOn U g n B) :
    JetsOn U (f ∘ g) n ((n.factorial:ℝ)*A*B^n) := by
  intro m hm x hx
  have est := norm_iteratedFDerivWithin_comp_le sf sg (n := m) (WithTop.coe_le_coe.mpr le_top)
    vo.uniqueDiffOn uo.uniqueDiffOn sub hx (C := A) (D := B)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen _ vo (sub hx)]; exact outer x hx i (hi.trans hm))
    (fun i hi him => by rw [iteratedFDerivWithin_of_isOpen _ uo hx]
                        exact (inner i (him.trans hm) x hx).trans (le_self_pow₀ b1 (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ uo hx] at est
  apply est.trans
  have fac : (m.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hm
  exact mul_le_mul (mul_le_mul_of_nonneg_right fac an) (pow_le_pow_right₀ b1 hm) (by positivity) (by positivity)

theorem linear_left {U : Set X} (uo : IsOpen U) {g : X → Y} (sg : ContDiffOn ℝ ∞ g U)
    (L : Y →L[ℝ] Z) (n : ℕ) {M : ℝ} (inner : JetsOn U g n M) :
    JetsOn U (L ∘ g) n (‖L‖*M) := by
  intro k hk x hx
  rw [L.iteratedFDeriv_comp_left (sg.contDiffAt (uo.mem_nhds hx)) (WithTop.coe_le_coe.mpr le_top)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left (inner k hk x hx) (norm_nonneg _))

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem inverse_family (n : ℕ) {M : ℝ} (m1 : 1 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {U : Set X}, IsOpen U → ∀ H : X → R, ContDiffOn ℝ ∞ H U →
      (∀ x ∈ U, IsUnit (H x) ∧ ‖Ring.inverse (H x)‖ ≤ M) →
      ∀ B : ℝ, 1 ≤ B → JetsOn U H n B → JetsOn U (Ring.inverse ∘ H) n (C * B^n) := by
  choose A nn ij using fun k => InverseJetBounds.at_unit (R := R) k
  let A₀ := ∑ k ∈ Finset.range (n+1), A k*M^(k+1)
  have mn : 0 ≤ M := zero_le_one.trans m1
  have an : 0 ≤ A₀ := Finset.sum_nonneg fun k _ => mul_nonneg (nn k) (pow_nonneg mn _)
  refine ⟨(n.factorial:ℝ)*A₀,by positivity,?_⟩
  intro U uo H sH unit B b1 bound
  let V : Set R := {v | IsUnit v}
  have sv : ContDiffOn ℝ ∞ Ring.inverse V := by
    intro v hv
    obtain ⟨u,hu⟩ := hv
    have s := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) u
    rw [hu] at s
    exact s.contDiffWithinAt
  have sub : MapsTo H U V := fun x hx => (unit x hx).1
  apply compose uo Units.isOpen sv sH sub n an b1 _ bound
  intro x hx k hk
  apply ((ij k (H x) (unit x hx).1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (unit x hx).2 _) (nn k))).trans
  exact Finset.single_le_sum (f := fun j => A j*M^(j+1)) (fun j _ => mul_nonneg (nn j) (pow_nonneg mn _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

end
end Conformal49.FiniteJetCalculus
