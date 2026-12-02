import Conformal49.ReferenceFlow

/-! Uniform first derivatives of the actual coefficients follow from control of
the background through order three. -/
namespace Conformal49.ReferenceFlow

open Set Filter Schlafli Schlafli.FourSymbolStability Schlafli.FourHamiltonSpeed
open Schlafli.FourDimReconstruction (E W ord principalCoefficient)
open ReferenceNeighborhood (Jet jet coefficients coefficients_jet pivotMatrix)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open scoped Topology

noncomputable section
set_option maxRecDepth 4000

abbrev ThirdJet := Jet × (E →L[ℝ] Jet)

def thirdJet (G : E → W) (x : E) : ThirdJet := (jet G x, fderiv ℝ (jet G) x)

theorem thirdJet_first (G : E → W) (x : E) : (thirdJet G x).1 = jet G x := rfl

private def derivativeSize (w : ThirdJet) : ℝ := ‖fderiv ℝ coefficients w.1‖ * ‖w.2‖

private theorem openRegular : IsOpen {z : Jet | (pivotMatrix z).det ≠ 0} :=
  isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)

private theorem coeffSmooth {z : Jet} (hz : (pivotMatrix z).det ≠ 0) :
    ContDiffAt ℝ ord coefficients z :=
  ReferenceNeighborhood.coefficients_smooth_on_regular.contDiffAt (openRegular.mem_nhds hz)

private theorem derivativeSize_cont {z : ThirdJet} (hz : (pivotMatrix z.1).det ≠ 0) :
    ContinuousAt derivativeSize z :=
  (((coeffSmooth hz).fderiv_right (m := 0) (by simp [ord])).continuousAt.comp
    continuous_fst.continuousAt).norm.mul continuous_snd.continuousAt.norm

private theorem derivative_control (G : E → W) (x : E) (hg : DifferentiableAt ℝ (jet G) x)
    (reg : (pivotMatrix (jet G x)).det ≠ 0) :
    DifferentiableAt ℝ (principalCoefficient G) x ∧
      ‖fderiv ℝ (principalCoefficient G) x‖ ≤ derivativeSize (thirdJet G x) := by
  have m := ((coeffSmooth reg).differentiableAt (by simp [ord])).hasFDerivAt.comp x hg.hasFDerivAt
  change HasFDerivAt (fun y => coefficients (jet G y)) _ x at m
  simp only [coefficients_jet] at m
  refine ⟨m.differentiableAt, ?_⟩
  rw [m.fderiv]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem reference_third_jet {O F a} (h : Reference O F a) :
    ContinuousAt (thirdJet (inChart F)) 0 := by
  have ho := h.isOpen.preimage splitChart.continuous
  have hz : (0:E) ∈ splitChart ⁻¹' O := by simpa using h.center
  have hs : ContDiffOn ℝ ord (inChart F) (splitChart ⁻¹' O) :=
    (ReferenceOperator.inChart_analytic h).contDiffOn_of_completeSpace
  have hj := (ReferenceNeighborhood.jet_smooth ho hs).contDiffAt (ho.mem_nhds hz)
  exact hj.continuousAt.prodMk ((hj.fderiv_right (m := 0) (by simp [ord])).continuousAt)

private def regularThird (w : ThirdJet) : Prop := (pivotMatrix w.1).det ≠ 0

private def thirdCoeff (w : ThirdJet) : Coeff := coefficients w.1

private def jetControl (w : ThirdJet) (V : Set Coeff) (L : ℝ) : Prop :=
  thirdCoeff w ∈ V ∧ regularThird w ∧ derivativeSize w < L

private theorem coeff_of_field (A : E → W) (x : E) : thirdCoeff (thirdJet A x) = principalCoefficient A x :=
  coefficients_jet A x

private theorem stable_derivative_jets (z : ThirdJet) (reg : regularThird z) :
    ∃ L : ℝ, 0 < L ∧ ∀ V ∈ 𝓝 (thirdCoeff z), ∃ s : ℝ, 0 < s ∧
      ∀ w ∈ Metric.ball z s, jetControl w V L := by
  let L := derivativeSize z + 1
  have gap : derivativeSize z < L := lt_add_one _
  have nonneg : 0 ≤ derivativeSize z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨L, nonneg.trans_lt gap, ?_⟩
  intro V hV
  have small : ∀ᶠ w : ThirdJet in 𝓝 z, derivativeSize w < L :=
    (derivativeSize_cont reg).tendsto (Iio_mem_nhds gap)
  have val : ∀ᶠ w : ThirdJet in 𝓝 z, thirdCoeff w ∈ V :=
    ((coeffSmooth reg).continuousAt.comp continuous_fst.continuousAt).tendsto hV
  have good : ∀ᶠ w : ThirdJet in 𝓝 z, regularThird w :=
    continuous_fst.continuousAt.tendsto (openRegular.mem_nhds reg)
  exact Metric.mem_nhds_iff.mp (val.and (good.and small))

private theorem control_at_field (G : E → W) (x : E) {L : ℝ} {V : Set Coeff}
    (hw : jetControl (thirdJet G x) V L) (hg : DifferentiableAt ℝ (jet G) x) :
    principalCoefficient G x ∈ V ∧ DifferentiableAt ℝ (principalCoefficient G) x ∧
      ‖fderiv ℝ (principalCoefficient G) x‖ ≤ L := by
  obtain ⟨v,ok,bound⟩ := hw
  rw [coeff_of_field] at v
  unfold regularThird at ok
  rw [thirdJet_first] at ok
  obtain ⟨smooth,estimate⟩ := derivative_control G x hg ok
  exact ⟨v,smooth,estimate.trans bound.le⟩

private theorem derivative_ball (A : E → W) {U : Set E} (hU : U ∈ 𝓝 (0:E))
    (reg : regularThird (thirdJet A 0)) (cont : ContinuousAt (thirdJet A) 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ V ∈ 𝓝 (principalCoefficient A 0),
      ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ U ∧
        ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → DifferentiableAt ℝ (jet G) x →
          dist (thirdJet G x) (thirdJet A x) < ε →
          principalCoefficient G x ∈ V ∧ DifferentiableAt ℝ (principalCoefficient G) x ∧
            ‖fderiv ℝ (principalCoefficient G) x‖ ≤ L := by
  obtain ⟨L,hL,st⟩ := stable_derivative_jets _ reg
  rw [coeff_of_field] at st
  refine ⟨L,hL,?_⟩
  intro V hV
  obtain ⟨s,hs,near⟩ := st V hV
  obtain ⟨r,hr,domain,inside⟩ := ReferenceNeighborhood.spatial_ball cont hU hs
  exact ⟨r,s/2,hr,half_pos hs,domain,fun G x hx hg close =>
    control_at_field G x (near _ (inside x hx (thirdJet G x) close)) hg⟩

private theorem ref_regular_third {O F a} (h : Reference O F a) : regularThird (thirdJet (inChart F) 0) := by
  unfold regularThird
  rw [thirdJet_first, ReferenceNeighborhood.pivotMatrix_jet]
  exact ReferenceOperator.central_pivot h

/-- One derivative bound is chosen from the reference jet before the desired
coefficient neighborhood, ball, nearby background or trajectory is chosen. -/
theorem coefficient_derivatives_on_fixed_ball {O F a} (h : Reference O F a) :
    ∃ L : ℝ, 0 < L ∧ ∀ V ∈ 𝓝 (principalCoefficient (inChart F) 0),
      ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
        ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → DifferentiableAt ℝ (jet G) x →
          dist (thirdJet G x) (thirdJet (inChart F) x) < ε →
          principalCoefficient G x ∈ V ∧ DifferentiableAt ℝ (principalCoefficient G) x ∧
            ‖fderiv ℝ (principalCoefficient G) x‖ ≤ L := by
  have ho := h.isOpen.preimage splitChart.continuous
  have hz : (0:E) ∈ splitChart ⁻¹' O := by simpa using h.center
  exact derivative_ball (inChart F) (ho.mem_nhds hz) (ref_regular_third h) (reference_third_jet h)

/-- Hamilton's equations for the normalized determinant of the geometric operator,
with a nonzero frequency all along the specified time interval. -/
def IsHamiltonCurve (G : E → W) (T : ℝ) (x ξ : ℝ → E) : Prop :=
  (∀ t ∈ Icc 0 T, ξ t ≠ 0) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt x (velocity (principalCoefficient G (x t)) (ξ t)) t) ∧
  (∀ t ∈ Icc 0 T, HasDerivAt ξ (fun i =>
    - deriv (fun s => normalized (principalCoefficient G (along (x t) (unitVector i) s)) (ξ t)) 0) t)

/-- A common time window and nested balls are valid for every smooth moving
background through a single third-jet tolerance. No separate coefficient or
coefficient-derivative data are supplied by the caller. -/
theorem flow_cutoff_of_third_jet {O F a} (h : Reference O F a) :
    ∃ τ ρ r ε : ℝ, 0 < τ ∧ 0 < ρ ∧ 0 < r ∧ 0 < ε ∧ ρ ≤ r/2 ∧
      Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W), ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        ∀ (T : ℝ) (x ξ : ℝ → E), T ∈ Icc τ (2*τ) →
          (∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0:E) r) →
          (∀ t ∈ Icc 0 T, dist (thirdJet G (x t)) (thirdJet (inChart F) (x t)) < ε) →
          IsHamiltonCurve G T x ξ → (∑ i, (x 0 i)^2 ≤ ρ^2) → ρ^2 < ∑ i, (x T i)^2 := by
  obtain ⟨L,_,ctrl⟩ := coefficient_derivatives_on_fixed_ball h
  obtain ⟨τ,ρ₀,hτ,hρ,V,hV,go⟩ := reference_cutoff h L
  obtain ⟨r,ε,hr,he,dom,near⟩ := ctrl V hV
  let ρ := min ρ₀ (r/2)
  have hpos : 0 < ρ := lt_min hρ (half_pos hr)
  have hsub : ρ ≤ ρ₀ := min_le_left _ _
  refine ⟨τ,ρ,r,ε,hτ,hpos,hr,he,min_le_right _ _,dom,?_⟩
  intro G hG T x ξ time inside close path enters
  have smooth := ReferenceNeighborhood.jet_smooth Metric.isOpen_ball hG
  have atTime (t : ℝ) (ht : t ∈ Icc 0 T) :=
    near G (x t) (inside t ht)
      ((smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (inside t ht))).differentiableAt (by simp [ord]))
      (close t ht)
  have cmp : ρ^2 ≤ ρ₀^2 := pow_le_pow_left₀ hpos.le hsub 2
  exact cmp.trans_lt (go T (principalCoefficient G) (fun t => fderiv ℝ (principalCoefficient G) (x t)) x ξ time
    (fun t ht => (atTime t ht).1) (fun t ht => (atTime t ht).2.1.hasFDerivAt)
    (fun t ht => (atTime t ht).2.2) path.1 path.2.1 path.2.2 (enters.trans cmp))

end
end Conformal49.ReferenceFlow

