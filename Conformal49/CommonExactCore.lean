import Conformal49.ControlledModes
import Conformal49.CommonModeAtlas
import Conformal49.FixedInverseBounds

/-! A bound for the zero-derivative defect of the seventh finite transport
expansion selects one exact physical core for a whole collection of backgrounds.
No uniform high-derivative bounds are needed to select that core. -/
namespace Conformal49.CommonExactCore
open Set Filter Metric Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ModeAtlas PeriodicParametrix ParametrixContinuity TorusFourier FrequencyGrid RegularizedModes
open VectorParametrix FixedInverseBounds
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open FieldJetBounds (fourthData)
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 500000

def FiniteBound {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere) (A : ℝ) : Prop :=
  ∀ j (η : Sphere) r, 1 ≤ r → ∀ i x, x ∈ ball x₀ a.inner →
    ‖a.defectAt (unitVector j) 7 η r i x‖ ≤ A/r^8

theorem for_modes (x₀ : E) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (A : ℝ) (ha : 0 ≤ A) :
    ∃ t > 0, t ≤ min b ρ ∧ ∀ {G : E → W} (u : Blocks G x₀ b),
      (∀ j (η : Sphere) r, 1 ≤ r → ∀ i x, x ∈ ball x₀ b → ‖(u j).defect η r i x‖ ≤ A/r^8) →
      ExactOn G x₀ b ρ t := by
  let C (j : Fin 4) := A*inverse_mass+‖unitVector j‖
  have cn (j : Fin 4) : 0 ≤ C j := add_nonneg (mul_nonneg ha inverse_mass_nonneg) (norm_nonneg _)
  obtain ⟨χ,sχ,near,gate⟩ := common_gate x₀ b C cn
  obtain ⟨d⟩ := BallChart.exists_chart x₀ hb
  obtain ⟨q⟩ := BallChart.exists_chart x₀ hρ
  obtain ⟨t,ht,sub,exactOn⟩ := fixed_gate hb hρ d q χ sχ near
  refine ⟨t,ht,sub,?_⟩
  intro G u bound
  apply exactOn u (gate u d ?_)
  intro j
  exact error_bound_of_point_bound (u j) ha (fun k => bound j (angles k) (radius k) (radius_ge k))

theorem for_atlases (x₀ : E) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (A : ℝ) :
    ∃ t > 0, t ≤ min b ρ ∧ ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere),
      a.inner = b → IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      FiniteBound a A → ExactOn G x₀ b ρ t := by
  obtain ⟨t,ht,sub,common⟩ := for_modes x₀ hb hρ (max 1 A) (zero_le_one.trans (le_max_left ..))
  refine ⟨t,ht,sub,?_⟩
  intro Ω G a inner op hg piv low
  subst b
  choose u bd using fun j => ControlledModes.from_finite_depth a op hg piv (unitVector j) 7 A (low j)
  exact common u bd

theorem at_reference {O F sc} (ref : Reference O F sc) (A : ℝ) :
    ∃ (R ε k T b : ℝ) (χ : E → ℝ), 0 < R ∧ 0 < ε ∧ 0 < k ∧ 0 < T ∧ k < b ∧
      ball (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ ρ > 0, ∃ t > 0, t ≤ min k ρ ∧ ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∃ a : Atlas (ball 0 R) G 0 Sphere, a.T = T ∧ a.r = b ∧ a.inner = k ∧ a.cutoff = χ ∧
          (FiniteBound a A → ExactOn G 0 k ρ t) := by
  obtain ⟨R,ε,k,T,b,χ,hR,he,hk,hT,kb,sub,all⟩ := CommonModeAtlas.atlases_at_reference ref
  refine ⟨R,ε,k,T,b,χ,hR,he,hk,hT,kb,sub,?_⟩
  intro ρ hρ
  obtain ⟨t,ht,leT,common⟩ := for_atlases (0:E) hk hρ A
  refine ⟨t,ht,leT,?_⟩
  intro G hg close
  obtain ⟨piv,a,atT,ar,inner,cut⟩ := all G hg close
  exact ⟨a,atT,ar,inner,cut,common a inner isOpen_ball hg piv⟩

end
end Conformal49.CommonExactCore
