import Schlafli.PeriodicBallChart
import Schlafli.PhysicalBallInverse

namespace Schlafli.PeriodicLocalExtension
open Set Filter Topology ParameterVariation GlobalPeriodicInput GlobalPeriodicBounds PhysicalBallInverse
open PhysicalGalerkin RealCauchyRightInverse TorusCauchyRightInverse
open scoped ContDiff Topology
noncomputable section

def axisCut (r c x : ℝ) :=
  Real.smoothTransition ((c-x)/(c-r))*Real.smoothTransition ((c+x)/(c-r))

def cutoff (r c : ℝ) (x : T) := ∏ i,axisCut r c (x i)

private theorem smooth_cutoff (r c : ℝ) : ContDiff ℝ ∞ (cutoff r c) := by
  apply contDiff_prod; intro i _
  have h := (contDiff_apply ℝ ℝ i : ContDiff ℝ ∞ (fun x : T => x i))
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.sub h).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add h).div_const _))

private theorem cut_one {r c : ℝ} (h : r<c) (x : T) (hx : ‖x‖≤r) : cutoff r c x=1 := by
  apply Finset.prod_eq_one
  intro i _
  have b:=abs_le.mp ((norm_le_pi_norm x i).trans hx : |x i|≤r)
  rw [axisCut,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)),mul_one]

private theorem cut_zero {r c : ℝ} (hc : 0<c) (h : r<c) (x : T) (hx : c≤‖x‖) : cutoff r c x=0 := by
  classical
  have large : ∃ i, c≤|x i| := by
    by_contra! hh; exact (not_lt_of_ge hx) ((pi_norm_lt_iff hc).mpr (fun i => hh i))
  obtain ⟨i,hi⟩ := large
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold axisCut
  rcases le_total (x i) 0 with hn|hp
  · rw [abs_of_nonpos hn] at hi
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : c+x i≤0) (sub_nonneg.mpr h.le)),mul_zero]
  · rw [abs_of_nonneg hp] at hi
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : c-x i≤0) (sub_nonneg.mpr h.le)),zero_mul]

/-- A smooth extension equals the given function on the inner ball and the
reference constant outside the intermediate ball. The original function needs
smoothness only on the specified larger ball. -/
def extend (r R : ℝ) (ref : ℝ) (F : T → ℝ) (x : T) := ref+cutoff r ((r+R)/2) x*(F x-ref)

theorem extend_eq {r R : ℝ} (h : r<R) (ref : ℝ) (F : T→ℝ) (x : T) (hx : ‖x‖≤r) :
    extend r R ref F x = F x := by
  rw [extend,cut_one (by linarith) x hx]; ring

theorem extend_smooth {r R : ℝ} (hr : 0<r) (hR : r<R) (ref : ℝ) (F : T → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R)) : ContDiff ℝ ∞ (extend r R ref F) := by
  let c := (r+R)/2
  have hc : r<c := by dsimp [c]; linarith
  have cb : c<R := by dsimp [c]; linarith
  apply contDiff_iff_contDiffAt.mpr; intro x
  by_cases hh : x∈Metric.ball (0:T) R
  · exact contDiffAt_const.add ((smooth_cutoff r c).contDiffAt.mul ((hF.contDiffAt (Metric.isOpen_ball.mem_nhds hh)).sub contDiffAt_const))
  · have gap : c<‖x‖ := cb.trans_le (le_of_not_gt (by simpa only [Metric.mem_ball,dist_zero_right] using hh))
    have nh := (isOpen_lt continuous_const (continuous_norm : Continuous (fun p : T => ‖p‖))).mem_nhds gap
    apply (contDiffAt_const (c:=ref)).congr_of_eventuallyEq
    filter_upwards [nh] with p hp
    simp only [extend,show cutoff r ((r+R)/2) p=0 from cut_zero (hr.trans hc) hc p (le_of_lt hp),zero_mul,add_zero]

def datum {r R : ℝ} (hr : 0<r) (hR : r<R) (ref : ℝ) (F : T → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R)) : Datum where
  val := fun p => ((extend r R ref F (PeriodicBallChart.physical p) : ℝ):ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp ((extend_smooth hr hR ref F hF).comp PeriodicBallChart.physical_smooth)

theorem datum_agrees {r R : ℝ} (hr : 0<r) (hR : r<R) (hsmall : r≤1/100) (ref : ℝ) (F : T→ℝ)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R)) (x : T) (hx : x∈Metric.ball 0 r) :
    (datum hr hR ref F hF).val (chart (observation x+TorusCauchyRightInverse.center)) = (F x:ℂ) := by
  change ((ref+cutoff r ((r+R)/2) (PeriodicBallChart.physical _) * (F (PeriodicBallChart.physical _) -ref):ℝ):ℂ)=_
  rw [PeriodicBallChart.on_ball hsmall x hx,cut_one (by linarith) _ (le_of_lt (by simpa [Metric.mem_ball] using hx))]
  push_cast; ring

theorem slab_read (v : Datum) (p : RealCauchyRightInverse.SpaceTime) (h : p.1∈Icc (0:ℝ) 1) :
    SmoothGalerkinLimitPDE.slice (by norm_num) (slab v 0 1) p.1 (point p.2.1 p.2.2) = v.val (chart p) := by
  change v.val ((projIcc 0 1 (by norm_num) p.1).val,point p.2.1 p.2.2)=_
  rw [projIcc_of_mem (by norm_num) h]; rfl

#print axioms extend_smooth
#print axioms datum_agrees
end
end Schlafli.PeriodicLocalExtension