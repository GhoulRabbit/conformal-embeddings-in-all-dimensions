import Conformal49.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Flow and inverse charts when the given field is smooth only on its physical patch. -/
namespace Conformal49.LocalFlow
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_extension {Ω : Set E} (op : IsOpen Ω) {f : E → F} (sm : ContDiffOn ℝ ∞ f Ω)
    {x : E} (hx : x ∈ Ω) : ∃ (g : E → F), ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,sub,_,hc,_,one⟩ := exists_smooth_tsupport_subset (op.mem_nhds hx)
  let cut (y : E) := Real.smoothTransition (2 * χ y)
  have hs : ContDiff ℝ ∞ cut := Real.smoothTransition.contDiff.comp (contDiff_const.mul hc)
  refine ⟨fun y => cut y • f y,contDiff_iff_contDiffAt.mpr (fun y => ?_),?_⟩
  · by_cases hy : y ∈ Ω
    · exact hs.contDiffAt.smul (sm.contDiffAt (op.mem_nhds hy))
    · have off : y ∉ tsupport χ := fun h => hy (sub h)
      have zero := not_mem_tsupport_iff_eventuallyEq.mp off
      apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [zero] with z hz
      change χ z = 0 at hz
      simp [cut,hz,Real.smoothTransition.zero_of_nonpos]
  · have near : ∀ᶠ y in 𝓝 x, (1/2:ℝ) < χ y :=
      hc.continuous.continuousAt.tendsto (Ioi_mem_nhds (by rw [one]; norm_num))
    filter_upwards [near] with y hy
    rw [show cut y = 1 from Real.smoothTransition.one_of_one_le (by linarith),one_smul]

variable [ProperSpace E] [CompleteSpace E]

/-- On a smaller common open time-and-space domain, the flow follows the original
field. Both initial points and endpoints lie inside the supplied local chart. -/
theorem flow_on_open {Ω : Set E} (op : IsOpen Ω) {v : E → E} (sm : ContDiffOn ℝ ∞ v Ω)
    {y₀ : E} (hy : y₀ ∈ Ω) :
    ∃ (U : Set (ℝ × E)) (flow : ℝ × E → E), IsOpen U ∧ (0,y₀) ∈ U ∧ ContDiffOn ℝ ∞ flow U ∧
      (∀ y, (0,y) ∈ U → flow (0,y) = y) ∧ ∀ z ∈ U, z.2 ∈ Ω ∧ flow z ∈ Ω ∧
        HasDerivAt (fun t : ℝ => flow (t,z.2)) (v (flow z)) z.1 := by
  obtain ⟨w,sw,agree⟩ := smooth_extension op sm hy
  obtain ⟨V,flow,vo,center,sf,init,sol⟩ := SmoothFlow.local_flow sw y₀
  have at0 := sf.contDiffAt (vo.mem_nhds center)
  have val := init y₀ center
  have inside : ∀ᶠ z in 𝓝 ((0:ℝ),y₀), flow z ∈ Ω :=
    at0.continuousAt.tendsto (op.mem_nhds (by rw [val]; exact hy))
  have ag : ∀ᶠ z in 𝓝 ((0:ℝ),y₀), w (flow z) = v (flow z) :=
    at0.continuousAt.tendsto (by rw [val]; exact agree)
  have initial : ∀ᶠ z in 𝓝 ((0:ℝ),y₀), z.2 ∈ Ω := continuousAt_snd.tendsto (op.mem_nhds hy)
  have memV : ∀ᶠ z in 𝓝 ((0:ℝ),y₀), z ∈ V := vo.mem_nhds center
  obtain ⟨U,sub,uo,ctr⟩ := mem_nhds_iff.mp (memV.and (initial.and (inside.and ag)))
  exact ⟨U,flow,uo,ctr,sf.mono (fun _ hx => (sub hx).1),fun y hy' => init y (sub hy').1,
    fun z hz => ⟨(sub hz).2.1,(sub hz).2.2.1,(sol z (sub hz).1).congr_deriv (sub hz).2.2.2⟩⟩

omit [ProperSpace E] in
/-- A local smooth inverse near a point of an open physical chart, with explicit
control that all inverse images remain in that chart. -/
theorem inverse_on_open {Ω : Set E} (op : IsOpen Ω) {f : E → E} (sm : ContDiffOn ℝ ∞ f Ω)
    {x : E} (hx : x ∈ Ω) (e : E ≃L[ℝ] E) (df : HasFDerivAt f e.toContinuousLinearMap x) :
    ∃ (U : Set E) (g : E → E), IsOpen U ∧ f x ∈ U ∧ g (f x) = x ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ z ∈ U, g z ∈ Ω ∧ f (g z) = z ∧ IsUnit (fderiv ℝ f (g z)) := by
  obtain ⟨F,hF,eqn⟩ := smooth_extension op sm hx
  have df' := df.congr_of_eventuallyEq eqn
  obtain ⟨V,g,vo,ctr,b,gs,works⟩ := PathFlow.inverse_patch hF x e df'
  have value := eqn.self_of_nhds
  rw [value] at ctr b
  have gt := (gs.contDiffAt (vo.mem_nhds ctr)).continuousAt
  have point : ∀ᶠ z in 𝓝 (f x), g z ∈ Ω := gt.tendsto (op.mem_nhds (by rw [b]; exact hx))
  have same : ∀ᶠ z in 𝓝 (f x), F (g z) = f (g z) := gt.tendsto (by rw [b]; exact eqn)
  have nearDer : fderiv ℝ F =ᶠ[𝓝 x] fderiv ℝ f := eqn.fderiv (𝕜 := ℝ)
  have der : ∀ᶠ z in 𝓝 (f x), fderiv ℝ F (g z) = fderiv ℝ f (g z) := gt.tendsto (by rw [b]; exact nearDer)
  have memV : ∀ᶠ z in 𝓝 (f x), z ∈ V := vo.mem_nhds ctr
  obtain ⟨U,sub,uo,inc⟩ := mem_nhds_iff.mp (memV.and (point.and (same.and der)))
  refine ⟨U,g,uo,inc,b,gs.mono (fun _ h => (sub h).1),?_⟩
  intro z hz
  obtain ⟨zV,zΩ,hs,hd⟩ := sub hz
  obtain ⟨hit,reg⟩ := works z zV
  exact ⟨zΩ,hs.symm.trans hit,hd ▸ reg⟩

end
end Conformal49.LocalFlow
