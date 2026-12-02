import Conformal49.VolterraEquation
import Conformal49.RayPrimitive

/-! Smooth dependence, in the uniform norm, of all coefficient values
on the entire segment from time zero to the actual endpoint. -/
namespace Conformal49.VolterraSegments
open Set Filter Metric PathComposition TimeIntegration
open scoped Topology Interval ContDiff
noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable [ProperSpace P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def domain (T : ℝ) (B : Set P) := Ioo (-T) T ×ˢ B

def samples (F : ℝ × P → Z) (w : ℝ × P) : Paths Z := by
  classical
  let f (s : Time) := F ((s:ℝ)*w.1,w.2)
  exact if h : Continuous f then ⟨f,h⟩ else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P] in
theorem segment_mem {T : ℝ} {B : Set P} {z : ℝ × P} (hz : z ∈ domain T B) (a : Time) :
    ((a:ℝ)*z.1,z.2) ∈ domain T B := by
  refine ⟨abs_lt.mp ?_,hz.2⟩
  rw [abs_mul,abs_of_nonneg a.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) a.2.2).trans_lt (abs_lt.mpr hz.1)

omit [FiniteDimensional ℝ P] [ProperSpace P] [NormedSpace ℝ P] [NormedSpace ℝ Z] in
theorem samples_apply {T : ℝ} {B : Set P} {F : ℝ × P → Z} (hf : ContinuousOn F (domain T B))
    {z : ℝ × P} (hz : z ∈ domain T B) (a : Time) :
    samples F z a = F ((a:ℝ)*z.1,z.2) := by
  have cont : Continuous (fun s : Time => F ((s:ℝ)*z.1,z.2)) :=
    hf.comp_continuous ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
      (segment_mem hz)
  simp only [samples,dif_pos cont,ContinuousMap.coe_mk]

omit [FiniteDimensional ℝ P] in
theorem samples_global {F : ℝ × P → Z} (sf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (samples F) := by
  have smooth := (post_smooth (K := Time) sf).comp (RayPrimitive.segments (P := P)).contDiff
  have eq : samples F = (post F sf.continuous) ∘ (RayPrimitive.segments (P := P)) := by
    funext w; apply ContinuousMap.ext; intro s
    have cont : Continuous (fun a : Time => F ((a:ℝ)*w.1,w.2)) :=
      sf.continuous.comp ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
    simp only [samples,dif_pos cont]
    rfl
  exact eq ▸ smooth

theorem samples_smooth {T : ℝ} {B : Set P} (bo : IsOpen B) {F : ℝ × P → Z}
    (sf : ContDiffOn ℝ ∞ F (domain T B)) : ContDiffOn ℝ ∞ (samples F) (domain T B) := by
  intro z hz
  obtain ⟨t,ht,ltT⟩ := exists_between (abs_lt.mpr hz.1)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds hz.2)
  let C := Icc (-t) t ×ˢ closedBall z.2 (r/2)
  have tc : 0 ≤ t := (abs_nonneg _).trans ht.le
  have inC : z ∈ C := ⟨⟨(abs_lt.mp ht).1.le,(abs_lt.mp ht).2.le⟩,mem_closedBall_self (half_pos hr).le⟩
  have inside : C ⊆ domain T B := fun q h => ⟨⟨(neg_lt_neg ltT).trans_le h.1.1,h.1.2.trans_lt ltT⟩,
    sub (closedBall_subset_ball (half_lt_self hr) h.2)⟩
  obtain ⟨g,sg,agree⟩ := RayPrimitive.extend_compact (isOpen_Ioo.prod bo) (isCompact_Icc.prod (isCompact_closedBall ..))
    ⟨z,inC⟩ inside sf
  have near : Ioo (-t) t ×ˢ ball z.2 (r/2) ∈ 𝓝 z :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨abs_lt.mp ht,mem_ball_self (half_pos hr)⟩
  apply ((samples_global sg).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [near] with q hq
  have qC : q ∈ C := ⟨⟨hq.1.1.le,hq.1.2.le⟩,ball_subset_closedBall hq.2⟩
  apply ContinuousMap.ext; intro s
  rw [samples_apply sf.continuousOn (inside qC),samples_apply sg.continuous.continuousOn (inside qC)]
  apply Eq.symm
  apply agree
  have prod := segment_mem (B := ball z.2 (r/2)) (z := q) (T := t) hq s
  exact ⟨⟨prod.1.1.le,prod.1.2.le⟩,ball_subset_closedBall prod.2⟩

end
end Conformal49.VolterraSegments
