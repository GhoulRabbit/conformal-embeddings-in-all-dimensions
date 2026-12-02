import Conformal49.GuardedComposition
import Conformal49.ImplicitJetBounds

/-! Solving an implicit equation with a uniformly invertible derivative
preserves a finite derivative guard. Each additional derivative costs one
power of the frequency, uniformly in the map and in that frequency. -/
namespace Conformal49.GuardedImplicit
open Set Filter GuardedComposition
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem lift (d n : ℕ) (M : ℝ) (m1 : 1 ≤ M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P : ℝ), 1 ≤ P → ∀ (U : Set X) (V : Set Y), IsOpen U → IsOpen V →
    ∀ (h : Y → Y) (g : X → Y) (L : X →L[ℝ] Y),
      ContDiffOn ℝ ∞ h V → ContDiffOn ℝ ∞ g U → MapsTo g U V → EqOn (h ∘ g) L U →
      ‖L‖ ≤ M → (∀ x ∈ U, ‖g x‖ ≤ M) →
      (∀ x ∈ U, IsUnit (fderiv ℝ h (g x)) ∧ ‖Ring.inverse (fderiv ℝ h (g x))‖ ≤ M) →
      (∀ k < n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (fderiv ℝ h) (g x)‖ ≤ M*P^(k-d)) →
      ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k g x‖ ≤ C*P^(k-(d+1)) := by
  have mn : 0 ≤ M := zero_le_one.trans m1
  induction n with
  | zero =>
    refine ⟨M,m1,?_⟩
    intro P hp U V uo vo h g L sh sg sub eqn ln size unit jet k hk x hx
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa using size x hx
  | succ n ih =>
    obtain ⟨B,b1,prior⟩ := ih
    have bn := zero_le_one.trans b1
    choose J jn invBound using fun k => InverseJetBounds.at_unit (R := Y →L[ℝ] Y) k
    let A (j : ℕ) := J j * M^(j+1)
    let Hc := constant (fun _ => M) (fun _ => B)
    let D := constant A Hc n
    have an (j : ℕ) : 0 ≤ A j := mul_nonneg (jn _) (pow_nonneg mn _)
    have hn (j : ℕ) : 0 ≤ Hc j := constant_nonneg (fun _ => mn) (fun _ => bn) _
    have dn : 0 ≤ D := constant_nonneg an hn n
    refine ⟨max B (M*D),b1.trans (le_max_left ..),?_⟩
    intro P hp U V uo vo h g L sh sg sub eqn ln size unit jets k hk x hx
    have pn := zero_le_one.trans hp
    have bg := prior P hp U V uo vo h g L sh sg sub eqn ln size unit
      (fun j hj => jets j (hj.trans (Nat.lt_succ_self _)))
    by_cases lower : k ≤ n
    · exact (bg k lower x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg pn _))
    have kn : k = n+1 := by omega
    subst k
    let H := fderiv ℝ h ∘ g
    have dh := sh.fderiv_of_isOpen vo (m := (∞ : WithTop ℕ∞)) (by simp)
    have sH : ContDiffOn ℝ ∞ H U := dh.comp sg sub
    have point : ∀ j ≤ n, ‖iteratedFDeriv ℝ j H x‖ ≤ Hc j*P^(j-d) := by
      intro j hj
      apply at_point (dh.contDiffAt (vo.mem_nhds (sub hx))) (sg.contDiffAt (uo.mem_nhds hx)) j d hp
        (fun _ => mn) (fun _ => bn)
      · exact fun m hm => jets m (Nat.lt_succ_of_le (hm.trans hj)) x hx
      · intro m hm
        apply (bg m (hm.trans hj) x hx).trans
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by omega)) bn
    have si : ContDiffAt ℝ ∞ Ring.inverse (H x) := by
      obtain ⟨u,hu⟩ := (unit x hx).1
      have su := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) u
      rwa [hu] at su
    have outer (j : ℕ) (_ : j ≤ n) : ‖iteratedFDeriv ℝ j Ring.inverse (H x)‖ ≤ A j :=
      (invBound j (H x) (unit x hx).1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (unit x hx).2 _) (jn _))
    have invJets := at_fixed_outer si (sH.contDiffAt (uo.mem_nhds hx)) n d hp an hn outer point
    let post : (Y →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) := (ContinuousLinearMap.compL ℝ X Y Y).flip L
    have normPost : ‖post‖ ≤ M := (post.opNorm_le_bound (norm_nonneg L)
      (fun K => K.opNorm_comp_le L |>.trans_eq (mul_comm ..))).trans ln
    have same : EqOn (fderiv ℝ g) (post ∘ (Ring.inverse ∘ H)) U :=
      fun z hz => ImplicitJetBounds.derivative_eq uo vo sh sg sub L eqn hz (unit z hz).1
    have atx := same.iteratedFDerivWithin (𝕜 := ℝ) n hx
    simp only [iteratedFDerivWithin_of_isOpen _ uo hx] at atx
    have smoothInv := si.comp x (sH.contDiffAt (uo.mem_nhds hx))
    rw [← norm_iteratedFDeriv_fderiv,atx,post.iteratedFDeriv_comp_left smoothInv (WithTop.coe_le_coe.mpr le_top)]
    apply (post.norm_compContinuousMultilinearMap_le _).trans
    apply (mul_le_mul normPost invJets (norm_nonneg _) mn).trans
    rw [show n+1-(d+1)=n-d by omega,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg pn _)

end
end Conformal49.GuardedImplicit
