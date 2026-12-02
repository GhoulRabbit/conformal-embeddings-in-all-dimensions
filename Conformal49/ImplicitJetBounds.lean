import Conformal49.FiniteJetCalculus

/-! Uniform finite-order derivative bounds for an implicitly specified lift
of a linear map. This applies to the position inverse and to the fixed
path of a nonlinear flow. There is no domain reduction in the induction. -/
namespace Conformal49.ImplicitJetBounds
open Set Filter PhysicalJetBounds FiniteJetCalculus
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [CompleteSpace Y]

private theorem inverse_smooth {U : Set X} {H : X → (Y →L[ℝ] Y)} (sH : ContDiffOn ℝ ∞ H U)
    (unit : ∀ x ∈ U, IsUnit (H x)) : ContDiffOn ℝ ∞ (Ring.inverse ∘ H) U := by
  intro x hx
  obtain ⟨u,hu⟩ := unit x hx
  have s := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) u
  rw [hu] at s
  exact s.comp_contDiffWithinAt x (sH x hx)

omit [CompleteSpace Y] in
theorem derivative_eq {U : Set X} {V : Set Y} (uo : IsOpen U) (vo : IsOpen V)
    {h : Y → Y} {g : X → Y} (sh : ContDiffOn ℝ ∞ h V) (sg : ContDiffOn ℝ ∞ g U)
    (sub : MapsTo g U V) (L : X →L[ℝ] Y) (identity : EqOn (h ∘ g) L U)
    {x : X} (hx : x ∈ U) (unit : IsUnit (fderiv ℝ h (g x))) :
    fderiv ℝ g x = (Ring.inverse (fderiv ℝ h (g x))).comp L := by
  let H := fderiv ℝ h (g x)
  let J := fderiv ℝ g x
  have dh := ((sh.contDiffAt (vo.mem_nhds (sub hx))).differentiableAt (by simp)).hasFDerivAt
  have dg := ((sg.contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have near : h ∘ g =ᶠ[𝓝 x] L := Filter.mem_of_superset (uo.mem_nhds hx) (fun _ hp => identity hp)
  have exactD : HasFDerivAt (h ∘ g) L x := L.hasFDerivAt.congr_of_eventuallyEq near
  have eqn : H.comp J = L := (dh.comp x dg).unique exactD
  apply ContinuousLinearMap.ext
  intro v
  have cancel := congrArg (fun D : Y →L[ℝ] Y => D (J v)) (Ring.inverse_mul_cancel H unit)
  have value := congrArg (fun D : X →L[ℝ] Y => D v) eqn
  change Ring.inverse H (H (J v)) = J v at cancel
  change H (J v) = L v at value
  exact cancel.symm.trans (congrArg (fun y : Y => (Ring.inverse H) y) value)

theorem lift (n : ℕ) (M : ℝ) (m1 : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Set X) (V : Set Y), IsOpen U → IsOpen V →
      ∀ (h : Y → Y) (g : X → Y) (L : X →L[ℝ] Y),
        ContDiffOn ℝ ∞ h V → ContDiffOn ℝ ∞ g U → MapsTo g U V → EqOn (h ∘ g) L U →
        ‖L‖ ≤ M → (∀ x ∈ U, ‖g x‖ ≤ M) →
        (∀ x ∈ U, IsUnit (fderiv ℝ h (g x)) ∧ ‖Ring.inverse (fderiv ℝ h (g x))‖ ≤ M) →
        (∀ k < n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (fderiv ℝ h) (g x)‖ ≤ M) →
        JetsOn U g n C := by
  induction n with
  | zero =>
    refine ⟨M,m1,?_⟩
    intro U V uo vo h g L sh sg sub id hL size unit jets k hk x hx
    have eqn : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [eqn,norm_iteratedFDeriv_zero]
    exact size x hx
  | succ n ih =>
    obtain ⟨B,b1,old⟩ := ih
    obtain ⟨A,ann,reverse⟩ := inverse_family (X := X) (R := Y →L[ℝ] Y) n m1
    let D := max 1 ((n.factorial:ℝ)*M*B^n)
    have d1 : 1 ≤ D := le_max_left .. 
    let C := max B (M*(A*D^n))
    refine ⟨C,b1.trans (le_max_left ..),?_⟩
    intro U V uo vo h g L sh sg sub id hL size unit jets
    have bg := old U V uo vo h g L sh sg sub id hL size unit (fun k hk => jets k (hk.trans (Nat.lt_succ_self _)))
    let H := fderiv ℝ h ∘ g
    have dh := sh.fderiv_of_isOpen vo (m := (∞ : WithTop ℕ∞)) (by simp)
    have sH : ContDiffOn ℝ ∞ H U := dh.comp sg sub
    have raw := compose uo vo dh sg sub n (zero_le_one.trans m1) b1
      (fun p hp k hk => jets k (Nat.lt_succ_of_le hk) p hp) bg
    have bounded : JetsOn U H n D := fun k hk x hx => (raw k hk x hx).trans (le_max_right ..)
    have ri := reverse uo H sH unit D d1 bounded
    let post : (Y →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) := (ContinuousLinearMap.compL ℝ X Y Y).flip L
    have pn : ‖post‖ ≤ M := (post.opNorm_le_bound (norm_nonneg L)
      (fun P => P.opNorm_comp_le L |>.trans_eq (mul_comm ..))).trans hL
    have sr := inverse_smooth sH (fun x hx => (unit x hx).1)
    have der := linear_left uo sr post n ri
    have agrees : EqOn (fderiv ℝ g) (post ∘ (Ring.inverse ∘ H)) U :=
      fun x hx => derivative_eq uo vo sh sg sub L id hx (unit x hx).1
    intro k hk x hx
    by_cases low : k ≤ n
    · exact (bg k low x hx).trans (le_max_left ..)
    · have eqn : k = n+1 := by omega
      rw [eqn,← norm_iteratedFDeriv_fderiv]
      have atx := agrees.iteratedFDerivWithin (𝕜 := ℝ) n hx
      rw [iteratedFDerivWithin_of_isOpen n uo hx,iteratedFDerivWithin_of_isOpen n uo hx] at atx
      rw [atx]
      have dn : 0 ≤ D := zero_le_one.trans d1
      exact (der n le_rfl x hx).trans
        ((mul_le_mul_of_nonneg_right pn (mul_nonneg ann (pow_nonneg dn _))).trans (le_max_right ..))

end
end Conformal49.ImplicitJetBounds
