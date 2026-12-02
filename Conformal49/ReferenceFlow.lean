import Conformal49.ReferenceNeighborhood
import Schlafli.FourDimAnalysis

/-! Short-time escape for the Hamilton flow of the actual reduced operator. -/
namespace Conformal49.ReferenceFlow

open Set Filter Schlafli Schlafli.FourSymbolStability Schlafli.FourHamiltonSpeed
open Schlafli.FourDimReconstruction (E W principalCoefficient)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open ReferenceNeighborhood (jet)
open scoped Topology

noncomputable section

theorem speed_neighborhood {O F a} (h : Reference O F a) :
    SpeedNeighborhood (principalCoefficient (inChart F) 0) := by
  obtain ⟨d,hd,eqn⟩ := ReferenceOperator.reference_determinant h
  have hz : (0 : X) ∉ unitSet := by simp [unitSet, dot]
  have hn : unitSet.Nonempty := ⟨unitVector 0, by simp [unitSet, dot, unitVector]⟩
  have regular (ξ : X) (hq : ξ ∈ unitSet) :
      gradient (principalCoefficient (inChart F) 0, ξ) ≠ 0 := by
    apply regular_of_equivalent_determinant _
      (frequencyEquiv FourDimSeed.frame FourDimSeed.frame_det_ne).symm hd eqn
    exact fun e => hz (e ▸ hq)
  obtain ⟨δ,hδ,hu⟩ := nearby_regular_pencils _ compact_unitSet hn regular
  exact speed_near_of_sphere hδ hu

theorem reference_cutoff {O F a} (h : Reference O F a) (L : ℝ) :
    FourDimAnalysis.HamiltonTimeCutoff (principalCoefficient (inChart F) 0) L :=
  FourDimAnalysis.hamilton_time_cutoff_at (speed_neighborhood h) L

/-- The time scale, inner ball, enclosing chart and two-jet tolerance are chosen
before the background, its Hamilton curve and the nonzero initial frequency.
The common coefficient derivative bound controls the possible turning of a ray. -/
theorem actual_flow_cutoff {O F a} (h : Reference O F a) (L : ℝ) :
    ∃ τ ρ r ε : ℝ, 0 < τ ∧ 0 < ρ ∧ 0 < r ∧ 0 < ε ∧ ρ ≤ r/2 ∧
      Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W) (T : ℝ) (B : ℝ → FourDimAnalysis.CoeffJet) (x ξ : ℝ → E),
        T ∈ Icc τ (2*τ) →
        (∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0:E) r) →
        (∀ t ∈ Icc 0 T, dist (jet G (x t)) (jet (inChart F) (x t)) < ε) →
        (∀ t ∈ Icc 0 T, HasFDerivAt (principalCoefficient G) (B t) (x t)) →
        (∀ t ∈ Icc 0 T, ‖B t‖ ≤ L) →
        (∀ t ∈ Icc 0 T, ξ t ≠ 0) →
        (∀ t ∈ Icc 0 T, HasDerivAt x (velocity (principalCoefficient G (x t)) (ξ t)) t) →
        (∀ t ∈ Icc 0 T, HasDerivAt ξ (fun i =>
          - deriv (fun s => normalized (principalCoefficient G (along (x t) (unitVector i) s)) (ξ t)) 0) t) →
        (∑ i, (x 0 i)^2 ≤ ρ^2) → ρ^2 < ∑ i, (x T i)^2 := by
  obtain ⟨τ,ρ₀,hτ,hρ,V,hV,go⟩ := reference_cutoff h L
  obtain ⟨r,ε,hr,he,dom,near⟩ := ReferenceNeighborhood.coefficients_on_fixed_ball h hV
  let ρ := min ρ₀ (r/2)
  have hpos : 0 < ρ := lt_min hρ (half_pos hr)
  have hsub : ρ ≤ ρ₀ := min_le_left _ _
  refine ⟨τ,ρ,r,ε,hτ,hpos,hr,he,min_le_right _ _,dom,?_⟩
  intro G T B x ξ time inside close dA hb nz dx dξ enters
  have cmp : ρ^2 ≤ ρ₀^2 := pow_le_pow_left₀ hpos.le hsub 2
  exact cmp.trans_lt (go T (principalCoefficient G) B x ξ time
    (fun t ht => near G _ (inside t ht) (close t ht)) dA hb nz dx dξ (enters.trans cmp))

theorem exists_reference_with_cutoffs :
    ∃ O F a, Reference O F a ∧
      ∀ L : ℝ, FourDimAnalysis.HamiltonTimeCutoff (principalCoefficient (inChart F) 0) L := by
  obtain ⟨O,F,a,h⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,a,h,reference_cutoff h⟩

end
end Conformal49.ReferenceFlow

