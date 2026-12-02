import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Compactness.Compact

namespace Schlafli.ShrinkingGerm
open Set Filter
open scoped Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/- All coordinates of the metric may be bundled in V. Smoothness is required
only on an open set around the origin, not at points outside the chart. -/
private theorem chain {U : Set E} (hU : IsOpen U) {f : E → V}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (j : ℕ) (r : ℝ) (x : E) (hx : r • x ∈ U) :
    iteratedFDeriv ℝ j (fun y : E => f (r • y)) x =
      r^j • iteratedFDerivWithin ℝ j f U (r • x) := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have hop := hU.preimage L.continuous
  have hi : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_of_lt (ENat.coe_lt_top j))
  have hh := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hop.uniqueDiffOn
    (x := x) (show L x ∈ U from hx) hi
  rw [iteratedFDerivWithin_of_isOpen j hop (show x ∈ L ⁻¹' U from hx)] at hh
  change iteratedFDeriv ℝ j (f ∘ L) x = _
  rw [hh]
  ext1 v
  change (iteratedFDerivWithin ℝ j f U (r • x)) (fun i => r • v i) =
    r^j • (iteratedFDerivWithin ℝ j f U (r • x)) v
  simpa using (iteratedFDerivWithin ℝ j f U (r • x)).map_smul_univ (fun _ => r) v

private theorem at_order {U K : Set E} (hU : IsOpen U) (hu : (0:E) ∈ U)
    (hK : IsCompact K) {f : E → V} (fz : f 0 = 0)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ K, r • x ∈ U ∧
      ‖iteratedFDeriv ℝ j (fun y : E => f (r • y)) x‖ < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro y _
  let A := iteratedFDerivWithin ℝ j f U
  have hi : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (le_of_lt (ENat.coe_lt_top j))
  have hA : ContinuousAt A 0 :=
    (hf.continuousOn_iteratedFDerivWithin hi hU.uniqueDiffOn 0 hu).continuousAt (hU.mem_nhds hu)
  have hc : Continuous (fun z : ℝ × E => z.1 • z.2) := continuous_fst.smul continuous_snd
  have hAy : ContinuousAt (fun z : ℝ × E => A (z.1 • z.2)) (0,y) := by
    have ht : Tendsto (fun z : ℝ × E => z.1 • z.2) (𝓝 (0,y)) (𝓝 (0:E)) := by
      simpa using (hc.continuousAt (x := ((0:ℝ),y))).tendsto
    unfold ContinuousAt
    simpa only [zero_smul, Function.comp_def] using hA.tendsto.comp ht
  have hb := ((continuous_fst.pow j).continuousAt.smul hAy).norm
  have vzero : ‖((0:ℝ)^j) • A ((0:ℝ) • y)‖ = 0 := by
    cases j with
    | zero => simp [A, norm_iteratedFDerivWithin_zero, fz]
    | succ j => simp
  have small := hb.eventually_lt (continuousAt_const (y := ε))
    (show ‖((0:ℝ)^j) • A ((0:ℝ) • y)‖ < ε by rw [vzero]; exact he)
  have stays : ∀ᶠ z : ℝ × E in 𝓝 (0,y), z.1 • z.2 ∈ U :=
    hc.continuousAt (hU.mem_nhds (by simpa using hu))
  filter_upwards [stays,small] with z hz hs
  exact ⟨hz, by rw [chain hU hf j z.1 z.2 hz]; exact hs⟩

/-- A *single* dilation makes every derivative up to an arbitrarily
prescribed finite order small on an entire fixed compact set. -/
theorem small_finite_jet {U K : Set E} (hU : IsOpen U) (hu : (0:E) ∈ U)
    (hK : IsCompact K) {f : E → V} (fz : f 0 = 0)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ K, r • x ∈ U ∧
      ∀ j ≤ s, ‖iteratedFDeriv ℝ j (fun y : E => f (r • y)) x‖ < ε := by
  induction s with
  | zero =>
    filter_upwards [at_order hU hu hK fz hf 0 he] with r hr
    intro x hx
    exact ⟨(hr x hx).1, fun j hj => (Nat.le_zero.mp hj) ▸ (hr x hx).2⟩
  | succ s ih =>
    filter_upwards [ih, at_order hU hu hK fz hf (s+1) he] with r old last
    intro x hx
    refine ⟨(old x hx).1, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with h|h
    · exact (old x hx).2 j (by omega)
    · subst j
      exact (last x hx).2

#print axioms small_finite_jet
end Schlafli.ShrinkingGerm
