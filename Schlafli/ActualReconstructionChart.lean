import Schlafli.TorusCauchyRightInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

namespace Schlafli.ActualReconstructionChart
open Set MeasureTheory PhysicalGalerkin RealCauchyRightInverse TorusCauchyRightInverse ParameterVariation Matrix
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def chart (x : T) := observation x+TorusCauchyRightInverse.center
def wrap (q : SpaceTime) : ℝ × Space := (q.1, point q.2.1 q.2.2)
abbrev J := Ioc (0:ℝ) 1
def cube : Set SpaceTime := J ×ˢ (J ×ˢ J)
def cylinder : Measure (ℝ × Space) := (volume.restrict J).prod volume

theorem determinant : LinearMap.det MovingSection.coords.toLinearMap=3 := by
  have co (p : T) : MovingSection.coords p = ![p 0+p 1+p 2,p 0-p 2,p 1-p 2] := by
    ext i; fin_cases i <;> rfl
  have ma : LinearMap.toMatrix' MovingSection.coords.toLinearMap =
      !![1,1,1;1,0,-1;0,1,-1] := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change MovingSection.coords _ i=_
    rw [co]
    fin_cases i <;> fin_cases j <;> norm_num [ThreeMovingPencil.I,Fin.isValue] <;> decide
  rw [← LinearMap.det_toMatrix',ma,Matrix.det_fin_three]
  change (1:ℝ)*0*(-1)-1*(-1)*1-1*1*(-1)+1*(-1)*0+1*1*1-1*0*0=3
  norm_num

private theorem time_space : MeasurePreserving spacetime (volume : Measure T) volume := by
  let a := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let b := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h := b.comp a
  exact h

private theorem chart_meas : Measurable chart :=
  (spacetime.continuous.comp MovingSection.coords.continuous |>.add continuous_const).measurable

theorem chart_measure :
    Measure.map chart volume = ENNReal.ofReal (1/3) • (volume : Measure SpaceTime) := by
  have d : LinearMap.det MovingSection.coords.toLinearMap ≠ 0 := by rw [determinant]; norm_num
  have m := Real.map_linearMap_volume_pi_eq_smul_volume_pi d
  rw [determinant] at m
  have d' : |(3:ℝ)⁻¹| = 1/3 := by norm_num
  rw [d'] at m
  let L : T → T := MovingSection.coords
  let S : T → SpaceTime := spacetime
  let a : SpaceTime → SpaceTime := fun q => q+TorusCauchyRightInverse.center
  have la : Measurable L := MovingSection.coords.continuous.measurable
  have sa : Measurable S := spacetime.continuous.measurable
  have tr := measurePreserving_add_right (volume : Measure ℝ) (1/2:ℝ)
  have aa : MeasurePreserving a volume volume := tr.prod (tr.prod tr)
  have lm : Measure.map L volume = ENNReal.ofReal (1/3) • volume := m
  have sm : Measure.map S volume = volume := time_space.map_eq
  change Measure.map (a ∘ (S ∘ L)) volume=_
  rw [←Measure.map_map aa.measurable (sa.comp la),←Measure.map_map sa la,lm,
    Measure.map_smul,sm,Measure.map_smul,aa.map_eq]

private theorem wrap_meas : Measurable wrap := by
  have pc : Continuous (fun q : ℝ × ℝ => point q.1 q.2) := by
    apply continuous_pi; intro i; fin_cases i
    · exact (AddCircle.continuous_mk' 1).comp continuous_fst
    · exact (AddCircle.continuous_mk' 1).comp continuous_snd
  exact (continuous_fst.prodMk (pc.comp continuous_snd)).measurable

theorem cover : MeasurePreserving wrap (volume.restrict cube) cylinder := by
  have circle : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict J) AddCircle.haarAddCircle := by
    have h := UnitAddCircle.measurePreserving_mk 0
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one,one_smul] using h
  have two := (MeasurePreserving.symm MeasurableEquiv.finTwoArrow
    (measurePreserving_finTwoArrow (AddCircle.haarAddCircle (T:=1)))).comp (circle.prod circle)
  have all := (MeasurePreserving.id (volume.restrict J)).prod two
  rw [Measure.prod_restrict,Measure.prod_restrict] at all
  exact all

/-- Lebesgue measure on the original Newton ball, pushed through the exact
affine chart and the torus quotient, is dominated by one third of dt dHaar. -/
theorem domination {R : ℝ} (hR : R≤1/6) {K : Set T} (hk : K ⊆ Metric.ball 0 R) :
    (volume.restrict K).map (wrap ∘ chart) ≤ ENNReal.ofReal (1/3) • cylinder := by
  have sub : K ⊆ chart ⁻¹' cube := by
    intro x hx
    obtain ⟨a,b,c⟩ := centered_ball hR (hk hx)
    exact ⟨⟨a.1,a.2.le⟩,⟨b.1,b.2.le⟩,⟨c.1,c.2.le⟩⟩
  have cm : MeasurableSet cube := measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  refine (Measure.map_mono (Measure.restrict_mono sub (le_refl volume)) (wrap_meas.comp chart_meas)).trans_eq ?_
  rw [←Measure.map_map wrap_meas chart_meas,←Measure.restrict_map chart_meas cm,chart_measure,
    Measure.restrict_smul,Measure.map_smul,cover.map_eq]

theorem integral_bound {R : ℝ} (hR : R≤1/6) {K : Set T} (hk : K ⊆ Metric.ball 0 R)
    (F : ℝ × Space → ℝ) (hf : Measurable F) (nn : ∀ q, 0≤F q) (hi : Integrable F cylinder) :
    (∫ x in K, F (wrap (chart x))) ≤ (1/3:ℝ) * ∫ t in J, ∫ y : Space, F (t,y) := by
  have s := domination hR hk
  have h := integral_mono_measure s (Filter.Eventually.of_forall nn) (hi.smul_measure (c:=ENNReal.ofReal (1/3)) ENNReal.ofReal_ne_top)
  rw [integral_map (wrap_meas.comp chart_meas).aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/3)] at h
  rwa [cylinder,integral_prod F hi] at h

#print axioms determinant
#print axioms cover
#print axioms domination
#print axioms integral_bound

private theorem ball_ae (R : ℝ) : Metric.ball (0:T) R =ᵐ[volume] Metric.closedBall 0 R :=
  ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 R).le
    (Metric.isOpen_ball.measurableSet.nullMeasurableSet) (isCompact_closedBall 0 R).measure_lt_top.ne

/-- Closed Newton ball, ordinary Lebesgue measure, and standard normalized
spatial Haar. Continuity alone supplies integrability at both time endpoints. -/
theorem closed_energy {R : ℝ} (hR : R≤1/6) (F : ℝ × Space → ℝ)
    (hf : Continuous F) (nn : ∀ q, 0≤F q) :
    (∫ x in Metric.closedBall (0:T) R, F (wrap (chart x))) ≤
      (1/3:ℝ) * ∫ t in J, ∫ y : Space, F (t,y) := by
  rw [setIntegral_congr_set (ball_ae R).symm]
  apply integral_bound hR (Subset.rfl) F hf.measurable nn
  have hi : IntegrableOn F (Icc (0:ℝ) 1 ×ˢ (univ : Set Space)) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hj : IntegrableOn F (J ×ˢ (univ : Set Space)) :=
    hi.mono_set (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl))
  change Integrable F (((volume : Measure ℝ).prod (volume : Measure Space)).restrict (J ×ˢ univ)) at hj
  rwa [←Measure.prod_restrict,Measure.restrict_univ] at hj

open SmoothGalerkinLimit SmoothGalerkinLimitPDE

/-- Apply the coordinate transfer directly to a physical Galerkin field on the
closed unit time slab. -/
theorem slab_energy {R : ℝ} (hR : R≤1/6) (V : Slab 0 1) :
    (∫ x in Metric.closedBall (0:T) R, ‖slice zero_le_one V (chart x).1
      (point (chart x).2.1 (chart x).2.2)‖^2) ≤
      (1/3:ℝ) * ∫ t in J, ∫ y : Space, ‖slice zero_le_one V t y‖^2 := by
  let F := fun p : ℝ × Space => ‖slice zero_le_one V p.1 p.2‖^2
  have fc : Continuous F := by
    exact (V.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)).norm.pow 2
  exact closed_energy hR F fc (fun q => sq_nonneg _)

#print axioms slab_energy

theorem slab_uniform {R M : ℝ} (hR : R≤1/6) (V : Slab 0 1)
    (hM : ∀ t ∈ Icc (0:ℝ) 1, (∫ y : Space, ‖slice zero_le_one V t y‖^2) ≤ M) :
    (∫ x in Metric.closedBall (0:T) R, ‖slice zero_le_one V (chart x).1
      (point (chart x).2.1 (chart x).2.2)‖^2) ≤ M/3 := by
  have finite : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    ⟨by simp [J,measurableSet_Ioc,Real.volume_Ioc]⟩
  letI := finite
  have nonnegative : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      (0:ℝ) ≤ ∫ y : Space, ‖slice zero_le_one V t y‖^2 :=
    Filter.Eventually.of_forall fun t => integral_nonneg (fun _ => sq_nonneg _)
  have pointwise : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      (∫ y : Space, ‖slice zero_le_one V t y‖^2) ≤ M :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hM t ⟨ht.1.le,ht.2⟩
  have bound := integral_mono_of_nonneg nonnegative (integrable_const M) pointwise
  have len : (∫ _ in J, M) = M := by simp [J,MeasureTheory.measureReal_def,Real.volume_Ioc]
  rw [len] at bound
  linarith only [slab_energy hR V,bound]

#print axioms slab_uniform
end
end Schlafli.ActualReconstructionChart
