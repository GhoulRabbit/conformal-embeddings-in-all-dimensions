import Conformal49.FiniteJetProducts

/-! A smooth scalar cutoff with fixed compact support maps local finite jet
bounds to global bounds of the same order, linearly in the input size. -/
namespace Conformal49.CutoffJetEstimates
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem off_zero {S : Set X} (sc : IsClosed S) (f : X → Y) (off : ∀ x ∉ S, f x = 0)
    {x : X} (hx : x ∉ S) (k : ℕ) : ‖iteratedFDeriv ℝ k f x‖ = 0 := by
  have same : EqOn f (fun _ => (0:Y)) Sᶜ := fun z hz => off z hz
  have eqn := same.iteratedFDerivWithin (𝕜 := ℝ) k hx
  simp only [iteratedFDerivWithin_of_isOpen _ sc.isOpen_compl hx] at eqn
  rw [eqn]
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero,norm_zero]
  | succ k => rw [iteratedFDeriv_succ_const]; simp

theorem bounded {U S : Set X} (uo : IsOpen U) (cs : IsCompact S) (sub : S ⊆ U)
    (χ : X → ℝ) (sχ : ContDiff ℝ ∞ χ) (off : ∀ x ∉ S, χ x = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → Y), ContDiffOn ℝ ∞ f U → ∀ M : ℝ, 0 ≤ M →
      JetsOn U f n M → JetsOn univ (fun x => χ x • f x) n (C*M) := by
  have each (k : ℕ) : ∃ D : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ k χ x‖ ≤ D :=
    cs.exists_bound_of_continuousOn (sχ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  choose D bd using each
  let A := ∑ k ∈ Finset.range (n+1), max 0 (D k)
  have an : 0 ≤ A := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  have jc : JetsOn U χ n A := by
    intro k hk x _
    by_cases hx : x ∈ S
    · exact (bd k x hx).trans ((le_max_right 0 (D k)).trans (Finset.single_le_sum (f := fun j => max 0 (D j))
        (fun j _ => le_max_left ..) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))
    · rw [off_zero cs.isClosed χ off hx]; exact an
  let b := ContinuousLinearMap.lsmul ℝ ℝ (E := Y)
  let C := ‖b‖*(2:ℝ)^n*A
  have cn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,cn,?_⟩
  intro f sf M mn jf
  have est := FiniteJetProducts.bilinear (X := X) (E := ℝ) (F := Y) (Z := Y) uo b
    sχ.contDiffOn sf n an mn jc jf
  intro k hk x _
  by_cases hx : x ∈ S
  · exact est k hk x (sub hx)
  · have zero (z : X) (hz : z ∉ S) : χ z • f z = 0 := by rw [off z hz,zero_smul]
    rw [off_zero cs.isClosed _ zero hx]
    exact mul_nonneg cn mn

end
end Conformal49.CutoffJetEstimates
