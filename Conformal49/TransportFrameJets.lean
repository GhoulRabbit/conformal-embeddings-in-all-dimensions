import Conformal49.FullTransportFrame
import Conformal49.StripEndpointJets

/-! One transport frame and its true inverse, with the same finite-order
bounds for every smooth coefficient on a prescribed time interval. -/
namespace Conformal49.TransportFrameJets
open Set FundamentalTransport VolterraSegments PhysicalJetBounds FullTransportFrame
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

theorem on_strip (T : ℝ) : ∃ H : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ H n M) ∧
    ∀ (Ω : Set (ℝ × P)) (U : Set P) (p₀ : P), 0 < T → IsOpen U → p₀ ∈ U → domain T U ⊆ Ω →
      ∀ C : ℝ × P → End V, ContDiffOn ℝ ∞ C (domain T U) →
      ∃ a : Frame Ω C p₀, a.T = T ∧ a.B = U ∧ ∀ (n : ℕ) (M : ℝ), 0 ≤ M →
        JetsOn (domain T U) C n M → JetsOn (domain T U) a.F n (H n M) ∧
          JetsOn (domain T U) (fun z => Ring.inverse (a.F z)) n (H n M) := by
  let L := ContinuousLinearMap.mul ℝ (End V)
  let R := -(ContinuousLinearMap.mul ℝ (End V)).flip
  let S := ‖L‖ + ‖R‖
  have sn : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  choose K kn bound using fun (n : ℕ) (M : ℝ) =>
    StripEndpointJets.endpoint (P := P) (V := End V) n T (S*(max 0 M))
      (mul_nonneg sn (le_max_left ..))
  let I : End V := 1
  refine ⟨fun n M => K n M*‖I‖,fun n M => mul_nonneg (kn n M) (norm_nonneg _),?_⟩
  intro Ω U p₀ hT uo inU sub C sC
  obtain ⟨a,atime,abase,eqF,eqJ⟩ := realizes_endpoints hT uo inU sub sC
  refine ⟨a,atime,abase,?_⟩
  intro n M mn jc
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  have ident : JetsOn U (fun _ : P => I) n ‖I‖ := by
    intro k _ x _
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ k => rw [iteratedFDeriv_succ_const]; simp
  have for_action (D : End V →L[ℝ] End (End V)) (dS : ‖D‖ ≤ S) :
      JetsOn (domain T U) (LinearFlowStrip.endpoint (D ∘ C) (fun _ => I)) n (K n M*‖I‖) := by
    have first := FiniteJetCalculus.linear_left opn sC D n jc
    have lift : JetsOn (domain T U) (D ∘ C) n (S*max 0 M) := by
      intro k hk x hx
      exact (first k hk x hx).trans (mul_le_mul dS (le_max_right ..) mn sn)
    exact bound n M U uo _ _ (D.contDiff.comp_contDiffOn sC) contDiffOn_const lift
      ‖I‖ (norm_nonneg _) ident
  have l := for_action L (le_add_of_nonneg_right (norm_nonneg _))
  have r := for_action R (le_add_of_nonneg_left (norm_nonneg _))
  constructor
  · rw [eqF]; exact l
  · intro k hk x hx
    have eqn := eqJ.iteratedFDerivWithin (𝕜 := ℝ) k hx
    simp only [iteratedFDerivWithin_of_isOpen _ opn hx] at eqn
    rw [eqn]
    exact r k hk x hx

def bound (P V : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (T : ℝ) : ℕ → ℝ → ℝ :=
  Classical.choose (on_strip (P := P) (V := V) T)

def Controlled (T : ℝ) (U : Set P) (A F : ℝ × P → End V) : Prop :=
  ∀ (n : ℕ) (M : ℝ), 0 ≤ M → JetsOn (domain T U) A n M →
    JetsOn (domain T U) F n (bound P V T n M) ∧
      JetsOn (domain T U) (fun z => Ring.inverse (F z)) n (bound P V T n M)

theorem realize {Ω : Set (ℝ × P)} {T : ℝ} {U : Set P} {p₀ : P} (hT : 0 < T)
    (uo : IsOpen U) (ctr : p₀ ∈ U) (sub : domain T U ⊆ Ω)
    {A : ℝ × P → End V} (sA : ContDiffOn ℝ ∞ A (domain T U)) :
    ∃ a : Frame Ω A p₀, a.T = T ∧ a.B = U ∧ Controlled T U A a.F :=
  (Classical.choose_spec (on_strip (P := P) (V := V) T)).2 Ω U p₀ hT uo ctr sub A sA

end
end Conformal49.TransportFrameJets
