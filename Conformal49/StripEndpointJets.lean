import Conformal49.VolterraCoefficientJets
import Conformal49.PathJetBounds
import Conformal49.FiniteJetProducts

/-! Finite spatial and temporal derivatives of the actual solution of a
parameter-dependent linear transport system on the given full strip. The
constant is chosen before the coefficient, domain and initial data. -/
namespace Conformal49.StripEndpointJets
open Set Filter VolterraEquation TimeIntegration VolterraNorms VolterraSegments PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem resolvent_smooth : ContDiff ℝ ∞ (VolterraNorms.resolvent (V := V)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro A
  obtain ⟨u,hu⟩ := invertible A
  have s := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) u
  rw [hu] at s
  exact s.comp A (contDiffAt_const.sub (op_smooth (V := V)).contDiffAt)

omit [CompleteSpace V] in
theorem coefficient (n : ℕ) (T M : ℝ) (mn : 0 ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : Set P), IsOpen U → ∀ A : ℝ × P → End V,
      ContDiffOn ℝ ∞ A (domain T U) → JetsOn (domain T U) A n M →
        JetsOn (domain T U) (LinearFlowStrip.coeff A) n B := by
  let b := ContinuousLinearMap.lsmul ℝ ℝ (E := Paths (End V))
  let t := ContinuousLinearMap.fst ℝ ℝ P
  let D := max ‖t‖ T
  let B := max 1 ((‖b‖*(2:ℝ)^n*D)*M)
  refine ⟨B,le_max_left ..,?_⟩
  intro U uo A sA ja
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  have jt : JetsOn (domain T U) t n D := FiniteJetProducts.linear t n (le_max_left ..) (by
    intro x hx; exact (abs_lt.mpr hx.1).le.trans (le_max_right ..))
  have sample : JetsOn (domain T U) (samples A) n M := by
    intro k hk x hx
    exact PathJetBounds.samples_bound uo sA hx k M mn (fun a => ja k hk _ (segment_mem hx a))
  have prod := FiniteJetProducts.bilinear (X := ℝ × P) (E := ℝ) (F := Paths (End V))
    (Z := Paths (End V)) opn b (f := fun z => z.1) (g := samples A)
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := P)).contDiffOn (samples_smooth uo sA) n
    (A := D) (B := M) ((norm_nonneg t).trans (le_max_left ..)) mn jt sample
  exact fun k hk x hx => (prod k hk x hx).trans (le_max_right ..)

theorem fundamental_operator (n : ℕ) (T M : ℝ) (mn : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : Set P), IsOpen U → ∀ A : ℝ × P → End V,
      ContDiffOn ℝ ∞ A (domain T U) → JetsOn (domain T U) A n M →
        JetsOn (domain T U) (VolterraNorms.resolvent ∘ LinearFlowStrip.coeff A) n K := by
  obtain ⟨B,b1,cb⟩ := coefficient (P := P) (V := V) n T M mn
  choose C cn dc using fun j => VolterraCoefficientJets.resolvent_jets (V := V) j
  let Q := ∑ j ∈ Finset.range (n+1), C j*(Real.exp B)^(j+1)
  have qn : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg (cn j) (by positivity)
  let K := max 1 ((n.factorial:ℝ)*Q*B^n)
  refine ⟨K,le_max_left ..,?_⟩
  intro U uo A sA ja
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  have jb := cb U uo A sA ja
  have sc : ContDiffOn ℝ ∞ (LinearFlowStrip.coeff A) (domain T U) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := P)).contDiffOn.smul (samples_smooth uo sA)
  have outer (x : ℝ × P) (hx : x ∈ domain T U) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j VolterraNorms.resolvent (LinearFlowStrip.coeff A x)‖ ≤ Q := by
    have size := jb 0 (Nat.zero_le n) x hx
    rw [norm_iteratedFDeriv_zero] at size
    apply ((dc j _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr size) _) (cn j))).trans
    exact Finset.single_le_sum (f := fun i => C i*(Real.exp B)^(i+1))
      (fun i _ => mul_nonneg (cn i) (by positivity)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have bound := FiniteJetCalculus.compose opn isOpen_univ (resolvent_smooth (V := V)).contDiffOn
    sc (fun _ _ => mem_univ _) n qn b1 outer jb
  exact fun k hk x hx => (bound k hk x hx).trans (le_max_right ..)

theorem endpoint (n : ℕ) (T M : ℝ) (mn : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set P), IsOpen U → ∀ (A : ℝ × P → End V) (v : P → V),
      ContDiffOn ℝ ∞ A (domain T U) → ContDiffOn ℝ ∞ v U →
      JetsOn (domain T U) A n M → ∀ D : ℝ, 0 ≤ D → JetsOn U v n D →
      JetsOn (domain T U) (LinearFlowStrip.endpoint A v) n (C*D) := by
  obtain ⟨K,k1,rb⟩ := fundamental_operator (P := P) (V := V) n T M mn
  let ev : Paths V →L[ℝ] V := ContinuousMap.evalCLM ℝ oneTime
  let c : V →L[ℝ] Paths V := constantPath
  let b : End (Paths V) →L[ℝ] End (Paths V) := ContinuousLinearMap.id ℝ _
  let C := ‖ev‖*((‖b‖*(2:ℝ)^n*K)*‖c‖)
  have kn : 0 ≤ K := zero_le_one.trans k1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro U uo A v sA sv ja D dn jv
  let H := VolterraNorms.resolvent ∘ LinearFlowStrip.coeff A
  let u (z : ℝ × P) := v z.2
  let pr := ContinuousLinearMap.snd ℝ ℝ P
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  have sc : ContDiffOn ℝ ∞ (LinearFlowStrip.coeff A) (domain T U) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := P)).contDiffOn.smul (samples_smooth uo sA)
  have sH : ContDiffOn ℝ ∞ H (domain T U) := (resolvent_smooth (V := V)).comp_contDiffOn sc
  have su : ContDiffOn ℝ ∞ u (domain T U) := sv.comp contDiffOn_snd (fun _ h => h.2)
  have ju : JetsOn (domain T U) u n D := by
    intro k hk x hx
    exact (InverseJetBounds.pull_nonexpansive uo sv pr (fun y => norm_snd_le y) k (x := x) hx.2).trans (jv k hk _ hx.2)
  have jw := FiniteJetCalculus.linear_left opn su c n ju
  have sw := c.contDiff.comp_contDiffOn su
  have p := FiniteJetProducts.bilinear opn b sH sw n kn (mul_nonneg (norm_nonneg _) dn)
    (rb U uo A sA ja) jw
  have prod : ContDiffOn ℝ ∞ (fun z => (H z) ((c ∘ u) z)) (domain T U) := sH.clm_apply sw
  have bound := FiniteJetCalculus.linear_left opn prod ev n p
  intro k hk x hx
  have eqn : ‖ev‖*((‖b‖*(2:ℝ)^n*K)*(‖c‖*D)) = C*D := by dsimp only [C]; ring
  exact (bound k hk x hx).trans_eq eqn

end
end Conformal49.StripEndpointJets
