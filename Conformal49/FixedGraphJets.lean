import Conformal49.ContractionBlock
import Conformal49.FiniteJetProducts

/-! Quantitative differentiation of a contraction equation along a smooth
fixed graph, including the parameter with the product norm. All constants
precede the unknown graph and depend on the order and the input bounds. -/
namespace Conformal49.FixedGraphJets
open Set Filter PhysicalJetBounds SmoothContraction
open scoped Topology ContDiff NNReal
noncomputable section
set_option maxHeartbeats 800000
variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace P] [CompleteSpace Y] in
private theorem residual_estimate (n : ℕ) (M : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (A : P × Y → Y) (x : P × Y), ContDiffAt ℝ ∞ A x → ‖x‖ ≤ M →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i A x‖ ≤ M) →
        ∀ k < n, ‖iteratedFDeriv ℝ k (fderiv ℝ (residual A)) x‖ ≤ J := by
  let I := ContinuousLinearMap.id ℝ (P × Y)
  let R := -(ContinuousLinearMap.inr ℝ P Y)
  let Q := max ‖I‖ M
  let J := max 0 (Q+‖R‖*M)
  refine ⟨J,le_max_left ..,?_⟩
  intro A x sA xs jets k hk
  have same : residual A = (fun v => I v + (R ∘ A) v) := by
    funext v
    apply Prod.ext
    · change v.1 = v.1 + -0; simp
    · change v.2-A v = v.2 + -(A v); rw [sub_eq_add_neg]
  have first : JetsOn ({x} : Set (P × Y)) I n Q := FiniteJetProducts.linear I n
    (le_max_left ..) (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact xs.trans (le_max_right ..))
  have order : (↑(k+1) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [norm_iteratedFDeriv_fderiv,same,iteratedFDeriv_add_apply' (I.contDiff.contDiffAt.of_le order)
    ((R.contDiff.contDiffAt.comp x sA).of_le order),R.iteratedFDeriv_comp_left sA order]
  apply (norm_add_le ..).trans
  apply (add_le_add (first _ (by omega) x (mem_singleton x))
    ((R.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (jets _ (by omega)) (norm_nonneg R)))).trans (le_max_right ..)

theorem graph (n : ℕ) (M : ℝ) (m1 : 1 ≤ M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (U : Set X) (V : Set (P × Y)), IsOpen U → IsOpen V →
      ∀ (A : P × Y → Y) (g : X → P × Y) (L : X →L[ℝ] P × Y),
        ContDiffOn ℝ ∞ A V → ContDiffOn ℝ ∞ g U → MapsTo g U V →
        EqOn (residual A ∘ g) L U → ‖L‖ ≤ M → (∀ x ∈ U, ‖g x‖ ≤ M) →
        (∀ x ∈ U, ContractingWith (1/2 : ℝ≥0) (fun v => A ((g x).1,v))) →
        (∀ x ∈ U, ∀ i ≤ max 1 n, ‖iteratedFDeriv ℝ i A (g x)‖ ≤ M) →
        JetsOn U g n C := by
  obtain ⟨J,_,rj⟩ := residual_estimate (P := P) (Y := Y) n M
  let B := max (max M J) (2*(1+M))
  have mb : M ≤ B := (le_max_left M J).trans (le_max_left ..)
  obtain ⟨C,c1,solve⟩ := ImplicitJetBounds.lift (X := X) (Y := P × Y) n B (m1.trans mb)
  refine ⟨C,c1,?_⟩
  intro U V uo vo A g L sA sg sub id ln size ct ja
  have sr : ContDiffOn ℝ ∞ (residual A) V := contDiffOn_fst.prodMk (contDiffOn_snd.sub sA)
  apply solve U V uo vo (residual A) g L sr sg sub id (ln.trans mb) (fun x hx => (size x hx).trans mb)
  · intro x hx
    have s := sA.contDiffAt (vo.mem_nhds (sub hx))
    have eqn : ‖fderiv ℝ A (g x)‖ = ‖iteratedFDeriv ℝ 1 A (g x)‖ := by
      simpa only [norm_iteratedFDeriv_zero] using (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := A) (x := g x) (n := 0))
    have fa := eqn.le.trans (ja x hx 1 (le_max_left ..))
    obtain ⟨unit,bnd⟩ := ContractionBlock.inverse_bound s (ct x hx) fa
    exact ⟨unit,bnd.trans (le_max_right ..)⟩
  · intro k hk x hx
    have s := sA.contDiffAt (vo.mem_nhds (sub hx))
    have localB := rj A (g x) s (size x hx) (fun i hi => ja x hx i (hi.trans (le_max_right ..))) k hk
    exact localB.trans ((le_max_right M J).trans (le_max_left ..))

end
end Conformal49.FixedGraphJets
