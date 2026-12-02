import Conformal49.AtlasFields
import Conformal49.DiagonalTruncation

/-! One solution field per frequency, with controlled growth of the field and
rapid decay of the defect in every spatial derivative simultaneously. -/
namespace Conformal49.RegularizedModes
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ModeAtlas OscillatoryEstimates
open scoped Topology ContDiff
noncomputable section

structure Modes (G : E → W) (x₀ : E) (b : ℝ) (K : Set E) (v : E) where
  field : K → ℝ → Fin 4 → E → ℂ
  defect : K → ℝ → Fin 4 → E → ℂ
  smooth : ∀ η r, 1 ≤ r → ∀ i, ContDiffOn ℝ ord (field η r i) (Metric.ball x₀ b) ∧
    ContDiffOn ℝ ord (defect η r i) (Metric.ball x₀ b)
  identity : ∀ η r, 1 ≤ r → ∀ c : ℂ, ∀ x ∈ Metric.ball x₀ b, ∀ i,
    reducedOperator G (fun j y => (c * field η r j y).re) x i =
      (c * (oscillation r ((η:E) ⬝ᵥ x) * (v i:ℂ) + defect η r i x)).re
  field_jets : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η r, 1 ≤ r → ∀ i x, x ∈ Metric.ball x₀ b →
    ‖iteratedFDeriv ℝ s (field η r i) x‖ ≤ C * r^(s+1)
  defect_jets : ∀ s d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η r, 1 ≤ r → ∀ i x, x ∈ Metric.ball x₀ b →
    ‖iteratedFDeriv ℝ s (defect η r i) x‖ ≤ C / r^d

theorem build {Ω : Set E} {G : E → W} {x₀ : E} {K : Set E} (a : Atlas Ω G x₀ K)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) (v : E) :
    Nonempty (Modes G x₀ a.inner K v) := by
  choose M nn bound using a.both_bounds op hg piv v
  obtain ⟨N,field,error⟩ := DiagonalTruncation.choose_depth M M
  refine ⟨⟨fun η r => a.profileAt v (N r) η r,fun η r => a.defectAt v (N r) η r,
    fun η r hr => a.smooth_pair op hg piv v (N r) η hr,
    fun η r hr c x hx i => a.packet_identity op hg piv v (N r) η hr c hx i,?_,?_⟩⟩
  · intro s
    obtain ⟨C,nn,step⟩ := field s
    exact ⟨C,nn,fun η r hr i x hx => ((bound (N r) s η r hr i x hx).1).trans (step r hr)⟩
  · intro s d
    obtain ⟨C,nn,step⟩ := error s d
    exact ⟨C,nn,fun η r hr i x hx => ((bound (N r) s η r hr i x hx).2).trans (step r hr)⟩

theorem on_regular_set {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω)
    {K : Set E} (compact : IsCompact K) (regular : ∀ η ∈ K, gradient (principalCoefficient G x₀,η) ≠ 0) :
    ∃ b > 0, ∀ v : E, Nonempty (Modes G x₀ b K v) := by
  obtain ⟨a⟩ := exists_atlas op hg piv hx compact regular
  exact ⟨a.inner,a.inner_pos,fun v => build a op hg piv v⟩

end
end Conformal49.RegularizedModes
