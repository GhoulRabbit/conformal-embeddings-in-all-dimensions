import Conformal49.LocalFlow
import Conformal49.TimeIntegration
import Conformal49.PathComposition

/-! Smooth time integration with parameters on a fixed two-sided strip. -/
namespace Conformal49.RayPrimitive
open Set Filter MeasureTheory
open PathComposition TimeIntegration
open scoped Topology Interval ContDiff
noncomputable section
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def primitive (f : ℝ × P → V) (z : ℝ × P) := ∫ s in (0:ℝ)..z.1, f (s,z.2)

private def segment (z : ℝ × P) : Paths (ℝ × P) :=
  ⟨fun s => ((s:ℝ)*z.1,z.2),(continuous_subtype_val.mul continuous_const).prodMk continuous_const⟩

def segments : (ℝ × P) →L[ℝ] Paths (ℝ × P) := by
  let L : (ℝ × P) →ₗ[ℝ] Paths (ℝ × P) :=
    { toFun := segment
      map_add' := by intro x y; ext1 s; exact Prod.ext (mul_add ..) rfl
      map_smul' := by intro a x; ext1 s; exact Prod.ext (mul_left_comm ..) rfl }
  refine L.mkContinuous 1 (fun z => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg z)).mpr
  intro s
  change max ‖(s:ℝ)*z.1‖ ‖z.2‖ ≤ max ‖z.1‖ ‖z.2‖
  apply max_le_max _ le_rfl
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) s.2.2

variable [ProperSpace P]

theorem smooth_global {f : ℝ × P → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  let ev := ContinuousMap.evalCLM ℝ (M := V) oneTime
  have smooth := ev.contDiff.comp ((integralOp (E := V)).contDiff.comp ((post_smooth (K := Time) hf).comp segments.contDiff))
  apply contDiffOn_univ.mp
  apply (contDiff_fst.smul smooth).contDiffOn.congr
  intro z _
  change primitive f z = z.1 • (∫ s in (0:ℝ)..1, extend (post f hf.continuous (segment z)) s)
  have eqn : (∫ s in (0:ℝ)..1, extend (post f hf.continuous (segment z)) s) =
      ∫ s in (0:ℝ)..1, f (s*z.1,z.2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    unfold TimeIntegration.extend
    rw [projIcc_of_mem zero_le_one (show s ∈ Icc 0 1 by simpa using hs)]
    rfl
  rw [eqn,intervalIntegral.smul_integral_comp_mul_right (fun s => f (s,z.2))]
  simp [primitive]

omit [CompleteSpace V] in
/-- A smooth extension agreeing on a prescribed compact set, in any finite-dimensional real domain. -/
theorem extend_compact {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {U C : Set D} (uo : IsOpen U) (compact : IsCompact C) (nonempty : C.Nonempty)
    (inside : C ⊆ U) {f : D → V} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : D → V, ContDiff ℝ ∞ g ∧ EqOn g f C := by
  obtain ⟨h,support,sm,bounds⟩ := uo.exists_smooth_support_eq
  obtain ⟨x,hx,low⟩ := compact.exists_isMinOn nonempty sm.continuous.continuousOn
  have pos : 0 < h x := lt_of_le_of_ne (bounds (mem_range_self x)).1
    (Ne.symm (show h x ≠ 0 from Function.mem_support.mp (support ▸ inside hx)))
  let c := h x / 3
  have hc : 0 < c := by dsimp [c]; positivity
  let a (y : D) := Real.smoothTransition ((h y-c)/c)
  have sa : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp ((sm.sub contDiff_const).div_const c)
  refine ⟨fun y => a y • f y,contDiff_iff_contDiffAt.mpr (fun y => ?_),?_⟩
  · by_cases hy : y ∈ U
    · exact sa.contDiffAt.smul (hf.contDiffAt (uo.mem_nhds hy))
    · have zero : h y = 0 := by by_contra nz; exact hy (support ▸ Function.mem_support.mpr nz)
      have small : ∀ᶠ v in 𝓝 y, h v < c := sm.continuous.continuousAt.tendsto (Iio_mem_nhds (zero ▸ hc))
      apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [small] with q hq
      simp [a,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) hc.le)]
  · intro q hq
    have hq' : h x ≤ h q := low hq
    have big : 1 ≤ (h q - c)/c := (le_div_iff₀ hc).mpr (by dsimp [c]; linarith only [hq',pos])
    simp [a,Real.smoothTransition.one_of_one_le big]

variable [FiniteDimensional ℝ P]

omit [CompleteSpace V] in
private theorem local_extension {T : ℝ} {B : Set P} (bo : IsOpen B) {f : ℝ × P → V}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-T) T ×ˢ B)) {z : ℝ × P} (hz : z ∈ Ioo (-T) T ×ˢ B) :
    ∃ g : ℝ × P → V, ContDiff ℝ ∞ g ∧ f z = g z ∧ primitive f =ᶠ[𝓝 z] primitive g := by
  obtain ⟨t,ht,ltT⟩ := exists_between (abs_lt.mpr hz.1)
  have ht0 : 0 ≤ t := (abs_nonneg _).trans ht.le
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds hz.2)
  let C := Icc (-t) t ×ˢ Metric.closedBall z.2 (r/2)
  have co : IsCompact C := isCompact_Icc.prod (isCompact_closedBall ..)
  have zC : z ∈ C := ⟨⟨(abs_lt.mp ht).1.le,(abs_lt.mp ht).2.le⟩,Metric.mem_closedBall_self (half_pos hr).le⟩
  have inside : C ⊆ (Ioo (-T) T ×ˢ B) :=
    fun q h => ⟨⟨(neg_lt_neg ltT).trans_le h.1.1,h.1.2.trans_lt ltT⟩,
      ball (Metric.closedBall_subset_ball (half_lt_self hr) h.2)⟩
  obtain ⟨g,reg,eqn⟩ := extend_compact (isOpen_Ioo.prod bo) co ⟨z,zC⟩ inside hf
  refine ⟨g,reg,(eqn zC).symm,?_⟩
  have near : Ioo (-t) t ×ˢ Metric.ball z.2 (r/2) ∈ 𝓝 z :=
    (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨abs_lt.mp ht,Metric.mem_ball_self (half_pos hr)⟩
  filter_upwards [near] with q hq
  apply intervalIntegral.integral_congr
  intro s hs
  have h : uIcc 0 q.1 ⊆ Icc (-t) t :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr ht0,ht0⟩ ⟨hq.1.1.le,hq.1.2.le⟩
  exact (eqn (show (s,q.2) ∈ C from ⟨h hs,Metric.ball_subset_closedBall hq.2⟩)).symm

theorem smooth_strip {T : ℝ} {B : Set P} (bo : IsOpen B) {f : ℝ × P → V}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-T) T ×ˢ B)) : ContDiffOn ℝ ∞ (primitive f) (Ioo (-T) T ×ˢ B) := by
  intro z hz
  obtain ⟨g,sg,_,agree⟩ := local_extension bo hf hz
  exact ((smooth_global sg).contDiffAt.congr_of_eventuallyEq agree).contDiffWithinAt

theorem time_derivative {T : ℝ} {B : Set P} (bo : IsOpen B) {f : ℝ × P → V}
    (hf : ContDiffOn ℝ ∞ f (Ioo (-T) T ×ˢ B)) {z : ℝ × P} (hz : z ∈ Ioo (-T) T ×ˢ B) :
    HasDerivAt (fun t => primitive f (t,z.2)) (f z) z.1 := by
  obtain ⟨g,sg,value,agree⟩ := local_extension bo hf hz
  rw [value]
  have d := ((sg.continuous.comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => z.2)))).integral_hasStrictDerivAt 0 z.1).hasDerivAt
  apply d.congr_of_eventuallyEq
  exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually agree

end
end Conformal49.RayPrimitive
