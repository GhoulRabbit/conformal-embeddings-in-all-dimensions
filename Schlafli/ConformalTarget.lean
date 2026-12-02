import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Maps.Basic

namespace Schlafli

abbrev Source4 := Fin 4 → ℝ
abbrev Target9 := Fin 9 → ℝ

/-- The project targets in Euclidean local coordinates. The index used in
ContDiffOn is C-infinity, not real analyticity. The predicate on the length
factor expresses either positivity or exact equality to one. -/
def LocalMetricTarget (n N : ℕ) (factor : ℝ → Prop) : Prop :=
  ∀ (Ω : Set (Fin n → ℝ)) (p : Fin n → ℝ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
    IsOpen Ω → p ∈ Ω →
    (∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => g x i j) Ω) →
    (∀ x ∈ Ω, (g x).PosDef) →
    ∃ (U : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → (Fin N → ℝ)) (a : (Fin n → ℝ) → ℝ),
      IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a U ∧
      (∀ x ∈ U, factor (a x)) ∧
      Topology.IsEmbedding (fun x : U => F x.val) ∧
      ∀ x ∈ U, ∀ v w : Fin n → ℝ,
        (∑ k : Fin N, (fderiv ℝ F x v) k * (fderiv ℝ F x w) k) =
          a x * (∑ i : Fin n, ∑ j : Fin n, g x i j * v i * w j)

def LocalConformal49 : Prop := LocalMetricTarget 4 9 (fun a => 0 < a)
def LocalConformal35 : Prop := LocalMetricTarget 3 5 (fun a => 0 < a)
def LocalIsometric36 : Prop := LocalMetricTarget 3 6 (fun a => a = 1)

/-- Every isometric realization in a fixed target dimension is in
particular a conformal realization in that same dimension. -/
theorem isometric_implies_conformal (n N : ℕ)
    (h : LocalMetricTarget n N (fun a => a = 1)) :
    LocalMetricTarget n N (fun a => 0 < a) := by
  intro Ω p g hΩ hp hsm hpd
  obtain ⟨U,F,a,hU,hu,hsub,hF,ha,hunit,hemb,heq⟩ := h Ω p g hΩ hp hsm hpd
  refine ⟨U,F,a,hU,hu,hsub,hF,ha,?_,hemb,heq⟩
  intro y hy
  rw [hunit y hy]
  exact zero_lt_one

#check LocalConformal49
#check LocalConformal35
#check LocalIsometric36

end Schlafli
