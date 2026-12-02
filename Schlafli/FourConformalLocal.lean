import Schlafli.CoordinateTransfer
import Schlafli.Immersion
import Schlafli.Rescaling
import Schlafli.ShrinkingGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Schlafli.FourConformalLocal

open Set Filter CoordinateTransfer
open scoped Topology NNReal
noncomputable section

abbrev X := Fin 4 → ℝ
abbrev Y := Fin 9 → ℝ
abbrev MetricField := X → Matrix (Fin 4) (Fin 4) ℝ

/-- The local equation with the conformal multiplier on the metric side. -/
def Pairing (g : MetricField) (F : X → Y) (a : X → ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ v w : X, (∑ i, fderiv ℝ F x v i * fderiv ℝ F x w i) =
    a x * (∑ i, ∑ j, g x i j * v i * w j)

/-- Convert the equation actually solved by the perturbation map,
`b • F*δ = g`, to a single smooth positive multiplier in the final theorem. -/
theorem reciprocal_pairing {g : MetricField} {F : X → Y} {b : X → ℝ} {U : Set X}
    (hb : ContDiffOn ℝ smoothOrder b U) (hp : ∀ x ∈ U, 0 < b x)
    (heq : ∀ x ∈ U, ∀ v w : X,
      b x * (∑ i, fderiv ℝ F x v i * fderiv ℝ F x w i) =
        ∑ i, ∑ j, g x i j * v i * w j) :
    ContDiffOn ℝ smoothOrder (fun x => (b x)⁻¹) U ∧
    (∀ x ∈ U, 0 < (b x)⁻¹) ∧ Pairing g F (fun x => (b x)⁻¹) U := by
  refine ⟨hb.inv (fun x hx => (hp x hx).ne'), fun x hx => inv_pos.mpr (hp x hx), ?_⟩
  intro x hx v w
  rw [← heq x hx v w, inv_mul_cancel_left₀ (hp x hx).ne']

/-- An injective differential at a point gives a topological embedding after restriction. -/
theorem embedding_near {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {U : Set X} {p : X}
    (hU : IsOpen U) (hp : p ∈ U) (hF : ContDiffOn ℝ smoothOrder F U)
    (hinj : Function.Injective (fderiv ℝ F p)) :
    ∃ W ⊆ U, IsOpen W ∧ p ∈ W ∧ Topology.IsEmbedding (fun x : W => F x.val) := by
  let D := fderiv ℝ F p
  obtain ⟨K, hK, hanti⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hinj
  have hstrict := (hF.contDiffAt (hU.mem_nhds hp)).hasStrictFDerivAt
    (show 1 ≤ smoothOrder by simp [smoothOrder])
  obtain ⟨S, hS, happrox⟩ := hstrict.approximates_deriv_on_nhds
    (c := K⁻¹ / 2) (Or.inr (half_pos (inv_pos.mpr hK)))
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp (inter_mem hS (hU.mem_nhds hp))
  have hA := happrox.mono_set (fun {x} h => (hW h).1)
  have hsmall : K⁻¹ / 2 < K⁻¹ := half_lt_self (inv_pos.mpr hK)
  have lower := (hanti.restrict W).add_lipschitzWith hA.lipschitz_sub hsmall
  have hantiF : AntilipschitzWith (K⁻¹ - K⁻¹ / 2)⁻¹ (fun x : W => F x.val) := by
    simpa [D, add_sub_cancel] using lower
  exact ⟨W, fun _ h => (hW h).2, ho, hw, (hantiF.isUniformEmbedding hA.lipschitz.uniformContinuous).isEmbedding⟩

/-- Shrinking an immersed solution gives exactly the embedding asserted in the paper. -/
theorem solution_of_pairing {Ω U : Set X} {p : X} {g : MetricField}
    {F : X → Y} {a : X → ℝ} (hU : IsOpen U) (hp : p ∈ U) (hsub : U ⊆ Ω)
    (hF : ContDiffOn ℝ smoothOrder F U) (ha : ContDiffOn ℝ smoothOrder a U)
    (hpos : ∀ x ∈ U, 0 < a x) (hpd : (g p).PosDef) (heq : Pairing g F a U) :
    LocalSolutionAt 4 9 Ω p g := by
  have hi := Immersion.injective_of_conformal_pairing _ _ hpd _ (hpos p hp) (heq p hp)
  obtain ⟨W, hW, ho, hw, emb⟩ := embedding_near hU hp hF hi
  exact ⟨W, F, a, ho, hw, hW.trans hsub, hF.mono hW, ha.mono hW,
    fun x hx => hpos x (hW hx), emb, fun x hx => heq x (hW hx)⟩

/-- The finite-order small-data existence statement needed of the analytic construction.
The fixed ball, derivative order and tolerance precede the quantifier on metrics. -/
def SmallData : Prop :=
  ∃ (R : ℝ) (k : ℕ) (ε : ℝ), 0 < R ∧ 0 < ε ∧
    ∀ (V : Set X) (g : MetricField), IsOpen V → Metric.closedBall 0 R ⊆ V →
      (∀ i j, ContDiffOn ℝ smoothOrder (fun x => g x i j) V) →
      (∀ x ∈ V, (g x).PosDef) →
      (∀ (i j : Fin 4) (x : X), x ∈ Metric.closedBall 0 R → ∀ d ≤ k,
        ‖iteratedFDeriv ℝ d (fun y => g y i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) x‖ < ε) →
      ∃ (F : X → Y) (a : X → ℝ), ContDiffOn ℝ smoothOrder F (Metric.ball 0 R) ∧
        ContDiffOn ℝ smoothOrder a (Metric.ball 0 R) ∧
        (∀ x ∈ Metric.ball 0 R, 0 < a x) ∧ Pairing g F a (Metric.ball 0 R)

/-- Finite-order control on one input ball suffices even when each output is
constructed on its own open neighborhood of the origin. -/
def GermSmallData : Prop :=
  ∃ (R : ℝ) (k : ℕ) (ε : ℝ), 0 < R ∧ 0 < ε ∧
    ∀ (V : Set X) (g : MetricField), IsOpen V → Metric.closedBall 0 R ⊆ V →
      (∀ i j, ContDiffOn ℝ smoothOrder (fun x => g x i j) V) →
      (∀ x ∈ V, (g x).PosDef) →
      (∀ (i j : Fin 4) (x : X), x ∈ Metric.closedBall 0 R → ∀ d ≤ k,
        ‖iteratedFDeriv ℝ d (fun y => g y i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) x‖ < ε) →
      ∃ (U : Set X) (F : X → Y) (a : X → ℝ), IsOpen U ∧ 0 ∈ U ∧ U ⊆ V ∧
        ContDiffOn ℝ smoothOrder F U ∧ ContDiffOn ℝ smoothOrder a U ∧
        (∀ x ∈ U, 0 < a x) ∧ Pairing g F a U

/-- A single small-data theorem implies the unrestricted four-dimensional coordinate theorem. -/
theorem local_conformal49_of_germ_small_data (h : GermSmallData) : LocalConformal49 := by
  obtain ⟨R, k, ε, hR, hε, solve⟩ := h
  intro Ω p g ho hp hg hpd
  obtain ⟨T, hT, _, hV, hv, base, pd, sm⟩ := MetricNormalization.normalize_metric ho p hp hg hpd
  apply transfer p T hT
  let V := (MetricNormalization.chart p T) ⁻¹' Ω
  let G := MetricNormalization.pullback g p T
  let K : Set X := Metric.closedBall 0 R
  have small (i j : Fin 4) := ShrinkingGerm.small_finite_jet hV hv (isCompact_closedBall (0 : X) R)
    (f := fun x => G x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
    (by simp [G, base]) ((sm i j).sub contDiffOn_const) k hε
  have allsmall := eventually_all.mpr (fun i => eventually_all.mpr (small i))
  obtain ⟨r, hr, hrpos⟩ := ((allsmall.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have rpos : 0 < r := hrpos
  let V' := (fun x : X => r • x) ⁻¹' V
  have maps : K ⊆ V' := fun x hx => (hr 0 0 x hx).1
  have smooth (i j) : ContDiffOn ℝ smoothOrder (fun x : X => G (r • x) i j) V' :=
    (sm i j).comp (contDiff_const_smul r).contDiffOn (fun _ hx => hx)
  obtain ⟨B, F, a, hB, memB, hBV, hf, ha, ap, eq⟩ := solve V' (fun x => G (r • x))
    (hV.preimage (continuous_const_smul r)) maps smooth (fun x hx => pd (r • x) hx)
    (fun i j x hx => (hr i j x hx).2)
  have mapsBack : Rescaling.dilatedDomain r B ⊆ V := by
    intro y hy
    have hy' := hBV (show r⁻¹ • y ∈ B from hy)
    change r • r⁻¹ • y ∈ V at hy'
    simpa [smul_smul, rpos.ne'] using hy'
  refine solution_of_pairing (Rescaling.dilatedDomain_open hB r)
    (by simpa [Rescaling.dilatedDomain] using memB) mapsBack
    (Rescaling.contDiffOn_dilatedMap hf r) (Rescaling.contDiffOn_factor ha r)
    (fun y hy => ap (r⁻¹ • y) hy) (pd 0 hv) ?_
  intro y hy v w
  exact Rescaling.conformal_equation rpos.ne' F a (fun x v w => ∑ i, ∑ j, G x i j*v i*w j)
    B (fun x hx => (hf.contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp [smoothOrder]))
    eq y hy v w

/-- A solver on the whole input ball meets the weaker germ condition. -/
theorem germ_small_data_of_small_data (h : SmallData) : GermSmallData := by
  obtain ⟨R, k, ε, hR, hε, solve⟩ := h
  refine ⟨R, k, ε, hR, hε, ?_⟩
  intro V g ho hV hg hp hn
  obtain ⟨F, a, hF, ha, hpos, eq⟩ := solve V g ho hV hg hp hn
  exact ⟨Metric.ball 0 R, F, a, Metric.isOpen_ball, Metric.mem_ball_self hR,
    Metric.ball_subset_closedBall.trans hV, hF, ha, hpos, eq⟩

theorem local_conformal49_of_small_data (h : SmallData) : LocalConformal49 :=
  local_conformal49_of_germ_small_data (germ_small_data_of_small_data h)

end
end Schlafli.FourConformalLocal
