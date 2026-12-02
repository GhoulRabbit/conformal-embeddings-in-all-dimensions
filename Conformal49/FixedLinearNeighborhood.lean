import Conformal49.UniformTransportCore
import Conformal49.BackgroundDifferences
import Conformal49.LinearizedGeometry

/-! Local surjectivity of the full conformal metric differential on one
positive ball throughout an ordinary finite-order neighborhood of the
constructed reference. The datum and nonzero conformal factor are arbitrary. -/
namespace Conformal49.FixedLinearNeighborhood
open Set Filter Metric PhysicalJetBounds FixedInverseBounds
open Schlafli.FourDimReconstruction
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open LinearizedGeometry (SolvesAll)
open scoped Topology ContDiff
noncomputable section

theorem at_reference {O F sc} (ref : Reference O F sc) :
    ∃ (R b η : ℝ) (k : ℕ), 0 < R ∧ 0 < b ∧ 0 < η ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ ρ > 0, ρ ≤ R → ∃ t > 0, t ≤ min b ρ ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) → JetsOn (ball (0:E) R) (G-inChart F) k η →
        ExactOn G 0 b ρ t ∧ SolvesAll G 0 ρ t := by
  obtain ⟨R,ε,b,L,hR,he,hb,dom,solve⟩ := UniformTransportCore.at_reference ref
  let A := inChart F
  let U := ball (0:E) R
  let η := min (ε/2) 1
  have hp : 0 < η := lt_min (half_pos he) zero_lt_one
  have ltε : η < ε := (min_le_left ..).trans_lt (half_lt_self he)
  have space := ref.isOpen.preimage splitChart.continuous
  have smooth : ContDiffOn ℝ ord A (splitChart ⁻¹' O) := (ReferenceOperator.inChart_analytic ref).contDiffOn_of_completeSpace
  have sa : ContDiffOn ℝ ord A U := smooth.mono (ball_subset_closedBall.trans dom)
  obtain ⟨N,nn,cap⟩ := FiniteModelFamily.compact_jets _ space A smooth _ (isCompact_closedBall (0:E) R) dom L
  have raw : JetsOn U A L N := fun j hj x hx => cap x (ball_subset_closedBall hx) j hj
  refine ⟨R,b,η,max L 4,hR,hb,hp,dom,?_⟩
  intro ρ hρ ρR
  obtain ⟨t,ht,small,all⟩ := solve (η+N) (add_nonneg hp.le nn) ρ hρ
  refine ⟨t,ht,small,?_⟩
  intro G sg diff
  have near (x : E) (hx : x ∈ U) :=
    (BackgroundDifferences.fourth_distance isOpen_ball sg sa hp.le (lower_order diff (le_max_right ..)) hx).trans_lt ltε
  have bg := BackgroundDifferences.add_reference isOpen_ball sg sa (lower_order diff (le_max_left ..)) raw
  obtain ⟨piv,actual⟩ := all G sg near bg
  refine ⟨actual,?_⟩
  have sub := ball_subset_ball (x := (0:E)) ρR
  apply LinearizedGeometry.of_reduced (small.trans (min_le_right ..)) (small.trans (min_le_left ..))
    (sg.mono sub) (fun x hx => piv x (sub hx))
  intro f sf
  obtain ⟨_,_,select⟩ := actual
  obtain ⟨u,su,eqn,_⟩ := select f sf
  exact ⟨u,su,eqn⟩

/-- The reference exists without further analytic or regularity hypotheses. -/
theorem constructed :
    ∃ O F sc, Reference O F sc ∧
    ∃ (R b η : ℝ) (k : ℕ), 0 < R ∧ 0 < b ∧ 0 < η ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ ρ > 0, ρ ≤ R → ∃ t > 0, t ≤ min b ρ ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) → JetsOn (ball (0:E) R) (G-inChart F) k η →
        ExactOn G 0 b ρ t ∧ SolvesAll G 0 ρ t := by
  obtain ⟨O,F,sc,ref⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,sc,ref,at_reference ref⟩

end
end Conformal49.FixedLinearNeighborhood
