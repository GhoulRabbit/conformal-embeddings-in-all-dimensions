import Conformal49.UniformFlow
import Conformal49.VolterraSegments

/-! Every Hamilton flow family on a prescribed strip, including an arbitrary
choice made earlier in the proof, satisfies the same fixed path equation. -/
namespace Conformal49.FlowSegmentEquation
open Set Filter UniformFlow TimeIntegration VolterraSegments PathComposition PathFlow
open scoped Topology Interval ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem path_identity {f : E → E} (cf : Continuous f) {K T : ℝ}
    (a : Family f K) {U : Set E} (sub : domain T U ⊆ strip K) {z : ℝ × E} (hz : z ∈ domain T U) :
    samples a.flow z = constantPath z.2 + z.1 • integralVelocity f cf (samples a.flow z) := by
  let p := samples a.flow z
  let w := post f cf p
  have ca := (a.smooth.mono sub).continuousOn
  apply ContinuousMap.ext
  intro s
  have der (r : ℝ) (hr : r ∈ Icc 0 1) :
      HasDerivAt (fun t : ℝ => a.flow (t*z.1,z.2)) (z.1 • extend w r) r := by
    let v : Time := ⟨r,hr⟩
    have hv := a.derivative _ (sub (segment_mem hz v))
    have arg : HasDerivAt (fun t : ℝ => t*z.1) z.1 r := by
      simpa only [one_mul] using (hasDerivAt_id' r).mul_const z.1
    have id : extend w r = f (a.flow (r*z.1,z.2)) := by
      unfold extend
      rw [projIcc_of_mem zero_le_one hr]
      change f (samples a.flow z v) = _
      rw [samples_apply ca hz]
    rw [id]
    exact hv.scomp r arg
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (s:ℝ))
    (f := fun t : ℝ => a.flow (t*z.1,z.2)) (f' := fun r => z.1 • extend w r)
    (fun r hr => der r (by rw [uIcc_of_le s.2.1] at hr; exact ⟨hr.1,hr.2.trans s.2.2⟩))
    ((continuous_const.smul (extend_cont w)).intervalIntegrable ..)
  change (∫ r in (0:ℝ)..(s:ℝ), z.1 • extend w r) =
    a.flow ((s:ℝ)*z.1,z.2) - a.flow ((0:ℝ)*z.1,z.2) at total
  rw [zero_mul,a.initial,intervalIntegral.integral_smul] at total
  change samples a.flow z s = z.2 + z.1 • ∫ t in (0:ℝ)..(s:ℝ), extend w t
  rw [samples_apply ca hz,total]
  abel

omit [CompleteSpace E] in
theorem path_size {f : E → E} {K T M Y : ℝ} (a : Family f K)
    {U : Set E} (sub : domain T U ⊆ strip K) (hM : 0 ≤ M) (speed : ∀ x, ‖f x‖ ≤ M)
    (space : ∀ y ∈ U, ‖y‖ ≤ Y) {z : ℝ × E} (hz : z ∈ domain T U) :
    ‖samples a.flow z‖ ≤ Y + |T| * M := by
  have yn : 0 ≤ Y := (norm_nonneg z.2).trans (space z.2 hz.2)
  apply (ContinuousMap.norm_le _ (add_nonneg yn (mul_nonneg (abs_nonneg _) hM))).mpr
  intro s
  have here := segment_mem hz s
  have d := a.displacement M hM speed _ (sub here)
  rw [samples_apply (a.smooth.mono sub).continuousOn hz]
  have v := norm_sub_norm_le (a.flow ((s:ℝ)*z.1,z.2)) z.2
  have clock : |(s:ℝ)*z.1| ≤ |T| := (abs_lt.mpr here.1).le.trans (le_abs_self _)
  have b := d.trans (mul_le_mul_of_nonneg_right clock hM)
  linarith [space z.2 hz.2]

end
end Conformal49.FlowSegmentEquation
