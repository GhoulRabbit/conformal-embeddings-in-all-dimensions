import Schlafli.FourSmoothingKernel
import Schlafli.FourLocalizedInverse

/-! Concrete L² multiplication cutoffs and uniform smallness on compact remainder families. -/
namespace Schlafli.FourL2Cutoff
open MeasureTheory Filter Set FourSmoothingKernel
open scoped Topology ENNReal
noncomputable section

abbrev H := L2 (volume : Measure Chart)

/-- A measurable scalar multiplier of absolute value at most one. -/
structure Multiplier where
  value : Chart → ℝ
  measurable : Measurable value
  bound : ∀ x, ‖value x‖ ≤ 1

namespace Multiplier

variable (φ : Multiplier)

private theorem mem (f : H) : MemLp (fun x => φ.value x * f x) 2 volume :=
  (Lp.memLp f).mono (φ.measurable.aestronglyMeasurable.mul (Lp.memLp f).1)
    (.of_forall (fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (φ.bound x)))

private def times (f : H) : H := (φ.mem f).toLp _
private theorem times_ae (f : H) : (φ.times f : Chart → ℝ) =ᵐ[volume] fun x => φ.value x * f x :=
  MemLp.coeFn_toLp _

private theorem times_norm (f : H) : ‖φ.times f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [φ.times_ae f] with x hx
  rw [hx,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (φ.bound x)

def op : H →L[ℝ] H := LinearMap.mkContinuous
  { toFun := φ.times
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [φ.times_ae (f+g), Lp.coeFn_add f g, Lp.coeFn_add (φ.times f) (φ.times g),
        φ.times_ae f, φ.times_ae g] with x hx hfg ht hf hg
      simp only [hx,hfg,ht,Pi.add_apply,hf,hg,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [φ.times_ae (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (φ.times f),
        φ.times_ae f] with x hx hcf ht hf
      simp only [hx,hcf,ht,Pi.smul_apply,smul_eq_mul,hf,RingHom.id_apply]
      ring }
  1 (fun f => by simpa using φ.times_norm f)

theorem op_ae (f : H) : (φ.op f : Chart → ℝ) =ᵐ[volume] fun x => φ.value x * f x := φ.times_ae f

theorem op_norm : ‖φ.op‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by simpa using φ.times_norm f)

private theorem localized_bound (f : H) (s : Set Chart) (hs : MeasurableSet s)
    (hφ : ∀ x ∉ s, φ.value x = 0) :
    ‖φ.op f‖ ≤ (eLpNorm (s.indicator (fun x => f x)) 2 volume).toReal := by
  let g := ((Lp.memLp f).indicator hs).toLp (s.indicator (fun x => f x))
  have ae_g : (g : Chart → ℝ) =ᵐ[volume] s.indicator (fun x => f x) :=
    MemLp.coeFn_toLp _
  have bound : ‖φ.op f‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [φ.op_ae f, ae_g] with x hx hg
    rw [hx,hg]
    by_cases mem : x ∈ s
    · rw [indicator_of_mem mem, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (φ.bound x)
    · simp [hφ x mem,indicator_of_not_mem mem]
  exact bound.trans_eq (Lp.norm_toLp _ _)

end Multiplier

/-- Strong L² convergence of arbitrary contractive multipliers supported in shrinking balls.
The centers may move with the radius. -/
theorem strong_zero (φ : ℝ → Multiplier) (center : ℝ → Chart)
    (supp : ∀ r > 0, ∀ x ∉ Metric.ball (center r) r, (φ r).value x = 0)
    (f : H) : Tendsto (fun r => (φ r).op f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,small⟩ := (Lp.memLp f).eLpNorm_indicator_le (by norm_num) (by norm_num) (half_pos he)
  apply (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
  refine ⟨min (1/2) (δ/2), lt_min (by norm_num) (half_pos hδ), fun r hr => ?_⟩
  have h1 : 2*r ≤ 1 := by linarith [hr.2.le.trans (min_le_left (1/2) (δ/2))]
  have h2 : 2*r ≤ δ := by linarith [hr.2.le.trans (min_le_right (1/2) (δ/2))]
  have hm : volume (Metric.ball (center r) r) ≤ ENNReal.ofReal δ := by
    rw [Real.volume_pi_ball _ hr.1, Fintype.card_fin]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    exact (mul_le_of_le_one_left (mul_nonneg zero_le_two hr.1.le)
      (pow_le_one₀ (mul_nonneg zero_le_two hr.1.le) h1)).trans h2
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (small _ measurableSet_ball hm)
  rw [ENNReal.toReal_ofReal (half_pos he).le] at le
  rw [dist_zero_right]
  exact (((φ r).localized_bound f _ measurableSet_ball (supp r hr.1)).trans le).trans_lt (half_lt_self he)

/-- One positive radius works for all members of the collectively compact family,
with the actual L² cutoff acting by pointwise multiplication. -/
theorem small_compact_family {Z : Type*} (φ : ℝ → Multiplier) (center : ℝ → Chart)
    (supp : ∀ r > 0, ∀ x ∉ Metric.ball (center r) r, (φ r).value x = 0)
    (errors : Z → H →L[ℝ] H) {K : Set H} (hc : IsCompact K)
    (range : ∀ z x, ‖x‖ = 1 → errors z x ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∃ R > (0 : ℝ), ∀ r ∈ Set.Ioo 0 R, ∀ z, ‖((φ r).op).comp (errors z)‖ < ε := by
  apply (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
  exact FourLocalizedInverse.uniformly_small_localized_errors (fun r => (φ r).op) errors K hc range
    (fun r => (φ r).op_norm) (fun f _ => strong_zero φ center supp f) he

end
end Schlafli.FourL2Cutoff

