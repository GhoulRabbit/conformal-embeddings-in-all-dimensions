import Schlafli.NewtonBackgroundGuard
import Schlafli.ConcreteNewtonStageJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.NewtonGuardedComposition
open NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail NewtonPointwise ConcreteNewtonStage
open scoped BigOperators ContDiff
noncomputable section

theorem ambient_derivatives {θ : ℕ → ℝ} (mono : Monotone θ) (ht : ∀ n, 1 ≤ θ n)
    (v : ℕ → Field) (r : ℕ) {M : ℝ} (guard : ∀ n, normAt (r+3) (ambient θ v (n+1)) ≤ M)
    (j n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ j (fun y => (ambient θ v (n+1) (descend y)).re) x‖ ≤
        (‖omega‖^j * θ n^(j-r)) * (embeddingConstant * M) := by
  rw [ambient_reproject mono v n]
  have h := NewtonBackgroundGuard.real_bounded j r (θ n) (ht n) (ambient θ v (n+1)) x
  rw [banded_fixed (ambient_banded mono v n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (guard n) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (ht n)) _)))

/-- For a smooth coefficient defined on an open set of jets, compact range
and zero-loss data-growth give all-order coefficient bounds with slope one.
The compact set and the derivative constants are independent of the stage. -/
theorem composition {E F V I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : I → ℝ) (ht : ∀ i, 0 ≤ T i) (Z : I → E → F) (D : Set E) (K U : Set F)
    (compact : IsCompact K) (op : IsOpen U) (incl : K ⊆ U) (g : F → V)
    (hg : ContDiffOn ℝ ∞ g U) (hz : ∀ i, ContDiff ℝ ∞ (Z i))
    (image : ∀ i x, x ∈ D → Z i x ∈ K)
    (bound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ D →
      ‖iteratedFDeriv ℝ j (Z i) x‖ ≤ C * (T i)^j) :
    ∀ j : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ i x, x ∈ D →
      ‖iteratedFDeriv ℝ j (g ∘ Z i) x‖ ≤ H * (T i)^j := by
  choose C hc zC using bound
  have gb (j : ℕ) : ∃ A : ℝ, ∀ v ∈ K, ‖iteratedFDerivWithin ℝ j g U v‖ ≤ A :=
    compact.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
      (m:=j) (WithTop.coe_le_coe.mpr le_top) op.uniqueDiffOn).mono incl)
  choose A gA using gb
  intro j
  let S := Finset.range (j+1)
  let L := 1 + ∑ k ∈ S, C k
  let B := ∑ k ∈ S, max 0 (A k)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hc k)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => le_max_left _ _
  refine ⟨(j.factorial : ℝ)*B*L^j, by positivity, fun i x hx => ?_⟩
  let O := (Z i) ⁻¹' U
  have ho : IsOpen O := op.preimage (hz i).continuous
  have xin : x ∈ O := incl (image i x hx)
  have est := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (s:=O) (t:=U)
    hg (hz i).contDiffOn (n:=j) (WithTop.coe_le_coe.mpr le_top) op.uniqueDiffOn ho.uniqueDiffOn
    (fun _ h => h) xin (C:=B) (D:=L*T i)
    (fun k hk => ((gA k (Z i x) (image i x hx)).trans (le_max_right 0 _)).trans
      (Finset.single_le_sum (f:=fun k => max 0 (A k)) (fun k _ => le_max_left _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))
    (fun k hk kj => by
      rw [iteratedFDerivWithin_of_isOpen k ho xin,mul_pow]
      have l : C k ≤ L := by
        have s := Finset.single_le_sum (f:=C) (fun k _ => hc k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le kj))
        dsimp [L,S]; linarith
      exact (zC k i x hx).trans (mul_le_mul_of_nonneg_right
        (l.trans (le_self_pow₀ hL (by omega))) (pow_nonneg (ht i) _)))
  rw [iteratedFDerivWithin_of_isOpen j ho xin,mul_pow] at est
  simpa only [mul_assoc] using est

#print axioms ambient_derivatives
#print axioms composition
end
end Schlafli.NewtonGuardedComposition
