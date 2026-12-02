import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

namespace Schlafli.FourLocalizedInverse

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

open Filter Set
open scoped Topology

omit [CompleteSpace E] in
/-- Shrinking contractive cutoffs make a collectively compact family of errors small
in operator norm. One cutoff works simultaneously for all backgrounds. -/
theorem uniformly_small_localized_errors {ι Z : Type*} {l : Filter ι}
    (cut : ι → Op E) (errors : Z → Op E) (K : Set E) (hc : IsCompact K)
    (hrange : ∀ z x, ‖x‖ = 1 → errors z x ∈ K)
    (hcut : ∀ i, ‖cut i‖ ≤ 1) (hstrong : ∀ x ∈ K, Tendsto (fun i => cut i x) l (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in l, ∀ z, ‖(cut i).comp (errors z)‖ < ε := by
  have hq : 0 < ε/4 := by positivity
  obtain ⟨t, hsub, ht, cover⟩ := hc.finite_cover_balls hq
  have near : ∀ᶠ i in l, ∀ y ∈ t, ‖cut i y‖ < ε/4 := by
    apply (eventually_all_finite ht).2
    intro y hy
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp (hstrong y (hsub hy)) _ hq)
  filter_upwards [near] with i hi
  intro z
  apply lt_of_le_of_lt (b := ε/2) _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos he).le
  intro x hx
  obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (cover (hrange z x hx))
  have hb : ‖errors z x - y‖ < ε/4 := by simpa [Metric.mem_ball,dist_eq_norm] using hdist
  have h1 := (cut i).le_opNorm (errors z x - y)
  have h2 := mul_le_mul_of_nonneg_right (hcut i) (norm_nonneg (errors z x-y))
  have h3 := norm_add_le (cut i (errors z x) - cut i y) (cut i y)
  rw [map_sub] at h1
  simp only [one_mul] at h2
  rw [sub_add_cancel] at h3
  change ‖cut i (errors z x)‖ ≤ ε/2
  linarith [hi y hy]

/-- The Neumann correction on the ambient low-order space, before restriction. -/
def correction (middle remainder : Op E) : Op E :=
  Ring.inverse (1 - remainder) * middle

theorem correction_equation (middle K : Op E) (hK : ‖K‖ < 1) (f : E) :
    correction middle K f - K (correction middle K f) = middle f := by
  have h := Ring.mul_inverse_cancel (1 - K) (isUnit_one_sub_of_norm_lt_one hK)
  have hop : (1-K)*correction middle K = middle := by
    rw [correction, ← mul_assoc, h, one_mul]
  exact DFunLike.congr_fun hop f

/-- A locally defined defect may be measured by its bounded extension K.
The middle and outer cutoffs need not be projections. -/
theorem exact_on_inner (inner middle outer K : Op E) (P : E → E)
    (hIn : ∀ x, inner (middle x) = inner x)
    (hOut : ∀ x, outer (middle x) = middle x)
    (hdef : ∀ x, K x = middle (outer x - P (outer x)))
    (hK : ‖K‖ < 1) (f : E) :
    inner (P (correction middle K f)) = inner f := by
  let w := correction middle K f
  have eqn : w - K w = middle f := correction_equation middle K hK f
  have hw : w = middle f + K w := (sub_eq_iff_eq_add).mp eqn
  have hsup : outer w = w := by
    calc outer w = outer (middle f + K w) := congrArg outer hw
         _ = middle f + K w := by rw [map_add, hOut, hdef, hOut]
         _ = w := hw.symm
  have hc := congrArg inner eqn
  rw [map_sub, hIn, hdef, hIn, hsup, map_sub] at hc
  simpa [w] using hc

/-- If an operator smooths its low-order input, one fixed correction controls every
higher seminorm tested this way. The same w works for every test T and constant C. -/
theorem estimate_correction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (middle K : Op E) (T : E →ₗ[ℝ] Z) (hK : ‖K‖ < 1) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ x, ‖T (K x)‖ ≤ C * ‖x‖) (f : E) :
    ‖T (correction middle K f)‖ ≤ ‖T (middle f)‖ + C * (‖middle f‖ / (1 - ‖K‖)) := by
  let w := correction middle K f
  have hw : w = middle f + K w := (sub_eq_iff_eq_add).mp (correction_equation middle K hK f)
  have b : ‖w‖ ≤ ‖middle f‖ + ‖K‖ * ‖w‖ :=
    calc ‖w‖ = ‖middle f + K w‖ := congrArg norm hw
         _ ≤ ‖middle f‖ + ‖K w‖ := norm_add_le _ _
         _ ≤ _ := add_le_add_left (K.le_opNorm _) _
  have low : ‖w‖ ≤ ‖middle f‖ / (1 - ‖K‖) :=
    (le_div_iff₀ (sub_pos.mpr hK)).mpr (by linarith)
  calc ‖T w‖ = ‖T (middle f) + T (K w)‖ := congrArg norm ((congrArg T hw).trans (T.map_add ..))
       _ ≤ ‖T (middle f)‖ + ‖T (K w)‖ := norm_add_le _ _
       _ ≤ _ := add_le_add_left ((hs w).trans (mul_le_mul_of_nonneg_left low hC)) _

end
end Schlafli.FourLocalizedInverse
