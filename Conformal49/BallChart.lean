import Conformal49.TorusExtension
import Conformal49.PeriodicJets

/-! A single periodic chart sends the whole torus into the physical
ball and agrees with the Euclidean coordinate map near its center. -/
namespace Conformal49.BallChart
open Set Filter TorusFourier
open scoped Topology ContDiff
noncomputable section

structure Chart (x₀ : X) (b : ℝ) where
  pos : Torus → X
  continuous : Continuous pos
  smooth : ContDiff ℝ ∞ (pos ∘ descend)
  inside : ∀ z, pos z ∈ Metric.ball x₀ b
  identity_near : pos ∘ descend =ᶠ[𝓝 x₀] id

theorem exists_chart (x₀ : X) {b : ℝ} (hb : 0 < b) : Nonempty (Chart x₀ b) := by
  have localcoord (i : Fin 4) : ∃ F : Field, ContDiff ℝ ∞ (F ∘ descend) ∧
      (F ∘ descend) =ᶠ[𝓝 x₀] fun x => (↑(x i):ℂ) :=
    TorusExtension.smooth_germ isOpen_univ ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)).contDiffOn) (mem_univ x₀)
  choose F sF eF using localcoord
  let p (z : Torus) : X := fun i => (F i z).re
  have cp : Continuous p := continuous_pi fun i => Complex.continuous_re.comp (F i).continuous
  have sp : ContDiff ℝ ∞ (p ∘ descend) := contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (sF i)
  have ep : p ∘ descend =ᶠ[𝓝 x₀] id := by
    filter_upwards [Filter.eventually_all.mpr eF] with x hx
    funext i
    exact congrArg Complex.re (hx i)
  obtain ⟨χ,sub,_,sc,_,hc⟩ := exists_smooth_tsupport_subset (Metric.ball_mem_nhds x₀ hb)
  let t (x : X) := Real.smoothTransition (2 * χ x)
  have st : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff.comp (contDiff_const.mul sc)
  let clamp (x : X) := x₀ + t x • (x-x₀)
  have sqc : ContDiff ℝ ∞ clamp := contDiff_const.add (st.smul (contDiff_id.sub contDiff_const))
  have inside (x : X) : clamp x ∈ Metric.ball x₀ b := by
    by_cases hx : x ∈ Metric.ball x₀ b
    · rw [Metric.mem_ball,dist_eq_norm] at hx ⊢
      simp only [clamp,t,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hx
    · have zero : χ x = 0 := Classical.byContradiction (fun h => hx (sub (subset_tsupport χ h)))
      simpa [clamp,t,zero,Real.smoothTransition.zero_of_nonpos] using Metric.mem_ball_self hb (x := x₀)
  have near : ∀ᶠ x in 𝓝 x₀, (1/2:ℝ) < χ x := sc.continuous.continuousAt.tendsto
    (Ioi_mem_nhds (by rw [hc]; norm_num))
  refine ⟨⟨clamp ∘ p,sqc.continuous.comp cp,sqc.comp sp,fun z => inside (p z),?_⟩⟩
  filter_upwards [near,ep] with x hx hpx
  change p (descend x) = x at hpx
  change x₀ + Real.smoothTransition (2*χ (p (descend x))) • (p (descend x)-x₀) = x
  rw [hpx,Real.smoothTransition.one_of_one_le (by linarith),one_smul,add_sub_cancel]

end
end Conformal49.BallChart
