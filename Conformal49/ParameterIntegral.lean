import Conformal49.RayPrimitive
import Mathlib.Topology.MetricSpace.Thickening

/-! Integration over a fixed time interval commutes with every parameter
direction on any open set containing the compact segment. -/
namespace Conformal49.ParameterIntegral
open Set Filter MeasureTheory
open PathComposition TimeIntegration
open scoped Topology Interval ContDiff
noncomputable section
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def integral (T : ℝ) (f : ℝ × P → V) (p : P) := ∫ t in (0:ℝ)..T, f (t,p)

private def mean : Paths V →L[ℝ] V := (ContinuousMap.evalCLM ℝ (M := V) oneTime).comp integralOp

private theorem mean_eq (T : ℝ) (g : ℝ → V) (h : Paths V) (eqn : ∀ s : Time, h s = g ((s:ℝ)*T)) :
    T • mean h = ∫ s in (0:ℝ)..T, g s := by
  have e : (∫ s in (0:ℝ)..1, TimeIntegration.extend h s) = ∫ s in (0:ℝ)..1, g (s*T) := by
    apply intervalIntegral.integral_congr
    intro s hs
    unfold TimeIntegration.extend
    have mem : s ∈ Icc (0:ℝ) 1 := by simpa using hs
    rw [projIcc_of_mem zero_le_one mem]
    exact eqn ⟨s,mem⟩
  change T • (∫ s in (0:ℝ)..1, TimeIntegration.extend h s) = _
  rw [e,intervalIntegral.smul_integral_comp_mul_right g]
  simp

theorem global_derivative (T : ℝ) {f : ℝ × P → V} (hf : ContDiff ℝ ∞ f) (p v : P) :
    fderiv ℝ (integral T f) p v = ∫ s in (0:ℝ)..T, fderiv ℝ f (s,p) (0,v) := by
  let b : Paths (ℝ × P) := ⟨fun s => ((s:ℝ)*T,0),(continuous_subtype_val.mul continuous_const).prodMk continuous_const⟩
  let L := (constantPath (E := ℝ × P)).comp (ContinuousLinearMap.inr ℝ ℝ P)
  let path (q : P) := b + L q
  have at_s (q : P) (s : Time) : path q s = ((s:ℝ)*T,q) := by
    change ((s:ℝ)*T, (0:P)) + (0,q) = _
    ext1 <;> simp
  have eqn : integral T f = fun q => T • mean (post f hf.continuous (path q)) := by
    funext q
    exact (mean_eq T (fun s => f (s,q)) _ (fun s => congrArg f (at_s q s))).symm
  have dl : HasFDerivAt path L p := L.hasFDerivAt.const_add b
  have sm := contDiff_infty_iff_fderiv.mp hf
  have d := ((mean (V := V)).hasFDerivAt.comp p ((post_derivative sm.1 sm.2.continuous (path p)).comp p dl)).const_smul T
  rw [eqn]
  have d' := d.fderiv
  change fderiv ℝ (fun q => T • mean (post f hf.continuous (path q))) p = _ at d'
  rw [d']
  apply mean_eq T (fun s => fderiv ℝ f (s,p) (0,v))
  intro s
  change fderiv ℝ f (path p s) (0,v) = _
  rw [at_s]

variable [FiniteDimensional ℝ P]

omit [CompleteSpace V] in
private theorem near_segment {T : ℝ} {Ω : Set (ℝ × P)} (op : IsOpen Ω) {f : ℝ × P → V}
    (hf : ContDiffOn ℝ ∞ f Ω) {p : P} (line : ∀ t ∈ uIcc 0 T, (t,p) ∈ Ω) :
    ∃ (g : ℝ × P → V), ContDiff ℝ ∞ g ∧ integral T f =ᶠ[𝓝 p] integral T g ∧
      ∀ t ∈ uIcc 0 T, f =ᶠ[𝓝 (t,p)] g := by
  let C := uIcc 0 T ×ˢ ({p} : Set P)
  have co : IsCompact C := isCompact_uIcc.prod isCompact_singleton
  have start : ((0:ℝ),p) ∈ C := ⟨left_mem_uIcc,mem_singleton p⟩
  have sub : C ⊆ Ω := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    have same : q = p := mem_singleton_iff.mp hq
    simpa only [same] using line t ht
  obtain ⟨δ,hδ,thick⟩ := co.exists_cthickening_subset_open op sub
  obtain ⟨g,sg,agree⟩ := RayPrimitive.extend_compact op (co.cthickening (r := δ))
    ⟨(0,p),Metric.self_subset_cthickening C start⟩ thick hf
  let O := Metric.thickening δ C
  have oo : IsOpen O := Metric.isOpen_thickening
  have inc : C ⊆ O := Metric.self_subset_thickening hδ C
  have val : EqOn f g O := (agree.mono (Metric.thickening_subset_cthickening δ C)).symm
  obtain ⟨J,B,_,bo,sJ,inB,rect⟩ := generalized_tube_lemma isCompact_uIcc isCompact_singleton oo inc
  refine ⟨g,sg,?_,?_⟩
  · filter_upwards [bo.mem_nhds (inB (mem_singleton p))] with q hq
    exact intervalIntegral.integral_congr fun t ht => val (rect ⟨sJ ht,hq⟩)
  · intro t ht
    filter_upwards [oo.mem_nhds (inc (show (t,p) ∈ C from ⟨ht,mem_singleton p⟩))] with w hw
    exact val hw

set_option maxHeartbeats 600000 in
theorem local_data {T : ℝ} {Ω : Set (ℝ × P)} (op : IsOpen Ω) {f : ℝ × P → V}
    (hf : ContDiffOn ℝ ∞ f Ω) {p : P} (line : ∀ t ∈ uIcc 0 T, (t,p) ∈ Ω) :
    ContDiffAt ℝ ∞ (integral T f) p ∧ ∀ v : P,
      fderiv ℝ (integral T f) p v = ∫ s in (0:ℝ)..T, fderiv ℝ f (s,p) (0,v) := by
  obtain ⟨g,sg,e,along⟩ := near_segment op hf line
  let sectionMap (q : P) : ℝ × P := (T,q)
  have ss : ContDiff ℝ ∞ sectionMap := contDiff_const.prodMk contDiff_id
  have sint : ContDiff ℝ ∞ (RayPrimitive.primitive g ∘ sectionMap) := (RayPrimitive.smooth_global sg).comp ss
  change ContDiff ℝ ∞ (integral T g) at sint
  refine ⟨sint.contDiffAt.congr_of_eventuallyEq e,?_⟩
  intro v
  rw [e.fderiv_eq,global_derivative T sg]
  exact intervalIntegral.integral_congr fun s hs => congrArg (fun L : (ℝ × P) →L[ℝ] V => L (0,v)) (along s hs).fderiv_eq.symm

end
end Conformal49.ParameterIntegral
