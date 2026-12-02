import Conformal49.GuardedImplicit
import Conformal49.FixedGraphJets

/-! Uniform derivative guards for a smooth fixed graph whose contraction
ratio in the unknown is at most one half. -/
namespace Conformal49.GuardedContraction
open Set Filter PhysicalJetBounds SmoothContraction
open scoped ContDiff Topology NNReal
noncomputable section
set_option maxHeartbeats 800000
variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem graph (d n : ℕ) (M : ℝ) (m1 : 1 ≤ M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Q : ℝ), 1 ≤ Q → ∀ (U : Set X) (V : Set (P × Y)), IsOpen U → IsOpen V →
    ∀ (A : P × Y → Y) (g : X → P × Y) (L : X →L[ℝ] P × Y),
      ContDiffOn ℝ ∞ A V → ContDiffOn ℝ ∞ g U → MapsTo g U V → EqOn (residual A ∘ g) L U →
      ‖L‖ ≤ M → (∀ x ∈ U, ‖g x‖ ≤ M) →
      (∀ x ∈ U, ContractingWith (1/2 : ℝ≥0) (fun v => A ((g x).1,v))) →
      (∀ x ∈ U, ∀ i ≤ max 1 n, ‖iteratedFDeriv ℝ i A (g x)‖ ≤ M*Q^(i-(d+1))) →
      ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k g x‖ ≤ C*Q^(k-(d+1)) := by
  let I := ContinuousLinearMap.id ℝ (P × Y)
  let R := -(ContinuousLinearMap.inr ℝ P Y)
  let K := max ‖I‖ M
  let B := max (max M (2*(1+M))) (K+‖R‖*M)
  have mb : M ≤ B := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨C,c1,work⟩ := GuardedImplicit.lift (X := X) (Y := P × Y) d n B (m1.trans mb)
  refine ⟨C,c1,?_⟩
  intro Q q1 U V uo vo A g L sA sg sub id ln size ct ja
  have sr : ContDiffOn ℝ ∞ (residual A) V := contDiffOn_fst.prodMk (contDiffOn_snd.sub sA)
  apply work Q q1 U V uo vo (residual A) g L sr sg sub id (ln.trans mb) (fun x hx => (size x hx).trans mb)
  · intro x hx
    have sa := sA.contDiffAt (vo.mem_nhds (sub hx))
    have first : ‖fderiv ℝ A (g x)‖ ≤ M := by
      have e := ja x hx 1 (le_max_left ..)
      rwa [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero,
        show 1-(d+1)=0 by omega,pow_zero,mul_one] at e
    obtain ⟨unit,bnd⟩ := ContractionBlock.inverse_bound sa (ct x hx) first
    exact ⟨unit,bnd.trans ((le_max_right ..).trans (le_max_left ..))⟩
  · intro j hj x hx
    have sa := sA.contDiffAt (vo.mem_nhds (sub hx))
    have eqn : residual A = (fun v => I v + (R ∘ A) v) := by
      funext v
      apply Prod.ext
      · change v.1 = v.1 + -0; simp
      · change v.2-A v = v.2 + -(A v); rw [sub_eq_add_neg]
    have jb : JetsOn ({g x} : Set (P × Y)) I (j+1) K := FiniteJetProducts.linear I _ (le_max_left ..)
      (by intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact (size x hx).trans (le_max_right ..))
    have order : (↑(j+1) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [norm_iteratedFDeriv_fderiv,eqn,iteratedFDeriv_add_apply' (I.contDiff.contDiffAt.of_le order)
      ((R.contDiff.contDiffAt.comp _ sa).of_le order),R.iteratedFDeriv_comp_left sa order]
    have cap := ja x hx (j+1) (hj.trans_le (le_max_right ..))
    rw [show j+1-(d+1)=j-d by omega] at cap
    have qge : 1 ≤ Q^(j-d) := one_le_pow₀ q1
    have kn : 0 ≤ K := (norm_nonneg I).trans (le_max_left ..)
    apply (norm_add_le ..).trans
    apply (add_le_add ((jb _ le_rfl _ (mem_singleton _)).trans (le_mul_of_one_le_right kn qge))
      ((R.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left cap (norm_nonneg R)))).trans
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans qge)

end
end Conformal49.GuardedContraction
