import Conformal49.UniformTransportCore
import Conformal49.FiniteDepthInverse
import Conformal49.FixedLinearNeighborhood

/-! Fixed-depth exact reconstruction throughout an actual neighborhood of
the constructed analytic reference. Both the finite expansion depth and
the ball are chosen before the smooth forcing or the varying background. -/
namespace Conformal49.FiniteDepthNeighborhood
open Set Metric TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open VectorParametrix PhysicalJetBounds FiniteDepthInverse
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

def ExactInputs (G : E → W) (R b ρ t : ℝ) : Prop :=
  ∃ a : Atlas (ball 0 R) G 0 Sphere, a.inner = b ∧
    ∀ f : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (f i) (ball 0 ρ)) →
    ∃ F : Inputs, (∀ i, ContDiff ℝ ord (F i ∘ descend)) ∧
      (∀ i, ContDiffOn ℝ ord (FiniteDepthInverse.combined a F i) (ball 0 b)) ∧
      ∀ x ∈ ball 0 t, ∀ i, reducedOperator G (FiniteDepthInverse.combined a F) x i = f i x

theorem at_reference {O F sc} (ref : Reference O F sc) :
    ∃ (R b η : ℝ) (k : ℕ), 0 < R ∧ 0 < b ∧ 0 < η ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
    ∀ ρ > 0, ρ ≤ R → ∃ t > 0, t ≤ min b ρ ∧
    ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) → JetsOn (ball (0:E) R) (G-inChart F) k η →
      ExactInputs G R b ρ t := by
  obtain ⟨R,ε,b,L,hR,he,hb,dom,atlas⟩ := UniformTransportCore.atlas_bounds ref 8
  let U := ball (0:E) R
  let A := inChart F
  let η := min (ε/2) 1
  have hp : 0 < η := lt_min (half_pos he) zero_lt_one
  have ltε : η < ε := (min_le_left ..).trans_lt (half_lt_self he)
  have space := ref.isOpen.preimage splitChart.continuous
  have smooth : ContDiffOn ℝ ord A (splitChart ⁻¹' O) := (ReferenceOperator.inChart_analytic ref).contDiffOn_of_completeSpace
  have sa : ContDiffOn ℝ ord A U := smooth.mono (ball_subset_closedBall.trans dom)
  obtain ⟨N,nn,cap⟩ := FiniteModelFamily.compact_jets _ space A smooth _ (isCompact_closedBall (0:E) R) dom L
  have raw : JetsOn U A L N := fun j hj x hx => cap x (ball_subset_closedBall hx) j hj
  obtain ⟨D,dn,cover⟩ := atlas (η+N) (add_nonneg hp.le nn)
  refine ⟨R,b,η,max L 4,hR,hb,hp,dom,?_⟩
  intro ρ hρ _
  obtain ⟨t,ht,small,common⟩ := FiniteDepthInverse.for_atlases (0:E) hb hρ dn
  refine ⟨t,ht,small,?_⟩
  intro G sg diff
  have near (x : E) (hx : x ∈ U) :=
    (BackgroundDifferences.fourth_distance isOpen_ball sg sa hp.le (lower_order diff (le_max_right ..)) hx).trans_lt ltε
  have bg := BackgroundDifferences.add_reference isOpen_ball sg sa (lower_order diff (le_max_left ..)) raw
  obtain ⟨piv,a,inner,bd⟩ := cover G sg near bg
  have low (j : Fin 4) (k : Mode) (i : Fin 4) (x : E) (hx : x ∈ ball 0 a.inner) :
      ‖a.defectAt (unitVector j) 8 (angles k) (radius k) i x‖ ≤ D/radius k^8 :=
    (bd j (angles k) (radius k) (radius_ge k) i x hx).trans (div_le_div_of_nonneg_left dn
      (pow_pos (radius_pos k) _) (pow_le_pow_right₀ (radius_ge k) (by decide : 8 ≤ 9)))
  refine ⟨a,inner,?_⟩
  intro f sf
  obtain ⟨H,sh,sol,eq⟩ := common a inner isOpen_ball sg piv low f sf
  exact ⟨H,sh,inner ▸ sol,eq⟩

theorem constructed :
    ∃ O F sc, Reference O F sc ∧
    ∃ (R b η : ℝ) (k : ℕ), 0 < R ∧ 0 < b ∧ 0 < η ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
    ∀ ρ > 0, ρ ≤ R → ∃ t > 0, t ≤ min b ρ ∧
    ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) → JetsOn (ball (0:E) R) (G-inChart F) k η →
      ExactInputs G R b ρ t := by
  obtain ⟨O,F,sc,ref⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,sc,ref,at_reference ref⟩

end
end Conformal49.FiniteDepthNeighborhood
