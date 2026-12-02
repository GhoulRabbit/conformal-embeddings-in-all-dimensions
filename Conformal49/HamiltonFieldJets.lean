import Conformal49.ReferenceJetControl
import Conformal49.UniformCutoff
import Conformal49.FiniteModelFamily

/-! Derivative bounds for the actual geometric Hamilton field from the
background embedding. The compact admissible third-jet region is fixed by
the reference before the differentiation order is specified. -/
namespace Conformal49.HamiltonFieldJets
open Set Filter Metric Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceNeighborhood (Jet jet)
open ReferenceFlow (ThirdJet thirdJet)
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open FieldJetBounds (regular model)
open PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1150000

private theorem open_left {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (p : S → Prop) (h : IsOpen {x | p x}) : IsOpen {w : S × T | p w.1} := h.preimage continuous_fst

private theorem regular_open : IsOpen {j : Jet | regular j} :=
  isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)

attribute [local irreducible] regular model

private def modelDomain : Set (ThirdJet × E) := {v | regular v.1.1}
private theorem model_open : IsOpen modelDomain :=
  open_left (S := ThirdJet) (T := E) (fun u => regular u.1)
    (open_left (S := Jet) (T := E →L[ℝ] Jet) regular regular_open)

private theorem smooth_model : ContDiffOn ℝ ∞ model modelDomain :=
  fun _ h => (FieldJetBounds.model_smooth h).contDiffWithinAt

theorem on_compact_guarded (S : Set ThirdJet) (cs : IsCompact S) (reg : ∀ v ∈ S, regular v.1)
    (D : ℝ) (d n : ℕ) (M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ P ≥ 1, ∀ (U : Set E), IsOpen U → ∀ G : E → W, ContDiffOn ℝ ord G U →
      (∀ x ∈ U, thirdJet G x ∈ S) → GuardedJets.On U G (d+3) (n+3) P M →
      GuardedJets.On (U ×ˢ ball (0:E) D) (field (energy G)) d n P C := by
  have sub : S ×ˢ closedBall (0:E) D ⊆ modelDomain := fun z hz => reg _ hz.1
  obtain ⟨C,cn,theory⟩ := FiniteModelFamily.bounded_guarded modelDomain model_open model smooth_model S cs D sub d n M mn
  refine ⟨C,cn,?_⟩
  intro P p1 U uo G sg inside raw
  have sj : ContDiffOn ℝ ∞ (thirdJet G) U := fun _ hx => (FieldJetBounds.third_smooth uo sg hx).contDiffWithinAt
  have jetBound : GuardedJets.On U (thirdJet G) d n P M := by
    intro j hj x hx
    have lower := GuardedJets.plain raw p1 mn (Nat.add_le_add_right hj 3)
    rw [show j+3-(d+3)=j-d by omega] at lower
    exact ReferenceJetControl.third uo sg j (mul_nonneg mn (pow_nonneg (zero_le_one.trans p1) _)) lower j le_rfl x hx
  have upper := theory P p1 U uo (thirdJet G) sj inside jetBound
  have point (x : E) (hx : x ∈ U) : regular (jet G x) := by
    have localR := reg _ (inside x hx)
    rwa [ReferenceFlow.thirdJet_first] at localR
  have eqn : EqOn (field (energy G)) (fun z : PhaseSpace => model (thirdJet G z.1,z.2)) (U ×ˢ ball (0:E) D) :=
    fun z hz => FieldJetBounds.field_eq uo sg hz.1 (point z.1 hz.1)
  intro k hk x hx
  have vo : IsOpen (U ×ˢ ball (0:E) D) := uo.prod isOpen_ball
  have dx := eqn.iteratedFDerivWithin (𝕜 := ℝ) k hx
  simp only [iteratedFDerivWithin_of_isOpen _ vo hx] at dx
  rw [dx]
  exact upper k hk x hx

theorem on_compact (S : Set ThirdJet) (cs : IsCompact S) (reg : ∀ v ∈ S, regular v.1)
    (D : ℝ) (n : ℕ) (M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : Set E), IsOpen U → ∀ G : E → W, ContDiffOn ℝ ord G U →
      (∀ x ∈ U, thirdJet G x ∈ S) → JetsOn U G (n+3) M →
      JetsOn (U ×ˢ ball (0:E) D) (field (energy G)) n C := by
  obtain ⟨C,cn,run⟩ := on_compact_guarded S cs reg D 0 n M mn
  exact ⟨C,cn,fun U uo G sg inside jets => GuardedJets.one.mp
    (run 1 le_rfl U uo G sg inside (GuardedJets.one.mpr jets))⟩

end
end Conformal49.HamiltonFieldJets
