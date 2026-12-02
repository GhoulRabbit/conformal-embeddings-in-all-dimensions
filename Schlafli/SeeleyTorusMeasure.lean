import Schlafli.SeeleyFourierField
import Schlafli.SeeleyBoxEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Schlafli.SeeleyNewtonTorus
open MeasureTheory Set Filter SeeleyCube NewtonTorusSmoothing TorusPhysicalNorm
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def intervalCell := Ico (-(1:ℝ)/2) (-1/2+1)
theorem cell_pretty : cell = Set.univ.pi (fun _ : Fin 3 => intervalCell) := by
  ext x; simp [cell,Set.mem_pi,intervalCell]

theorem fullLebesgue : boxMeasure Finset.univ = (volume : Measure P) := by
  change Measure.pi (marginal Finset.univ) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
  congr 1; funext i; simp [marginal]

theorem torus_cell_measure : MeasurePreserving NewtonPhysicalBounds.descend
    ((volume : Measure P).restrict cell) (volume : Measure Torus) := by
  have h1 : MeasurePreserving (β:=UnitAddCircle) ((↑):ℝ → UnitAddCircle)
      (volume.restrict intervalCell) (AddCircle.haarAddCircle) := by
    have h := AddCircle.measurePreserving_mk (1:ℝ) (-1/2)
    rw [AddCircle.volume_eq_smul_haarAddCircle] at h
    simp only [ENNReal.ofReal_one,one_smul] at h
    rwa [show volume.restrict intervalCell = volume.restrict (Ioc (-(1:ℝ)/2) (-1/2+1)) from
      Measure.restrict_congr_set Ico_ae_eq_Ioc]
  change MeasurePreserving _ ((Measure.pi (fun _ : Fin 3 => (volume:Measure ℝ))).restrict cell)
    (Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  rw [cell_pretty,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ => h1)

theorem tileMass (f : P → ℂ) (hf : Continuous f) (h : inside f) :
    (∫⁻ z : Torus, ‖tile f z‖ₑ^2) ≤ ∫⁻ x : P, ‖f x‖ₑ^2 := by
  rw [← torus_cell_measure.lintegral_comp ((tile_cont f hf).enorm.measurable.pow_const 2)]
  calc
    _ = ∫⁻ x in cell, ‖f x‖ₑ^2 := by
      apply lintegral_congr_ae
      apply (ae_restrict_iff' (by rw [cell_pretty]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico)).mpr
      exact Eventually.of_forall fun x hx => by simpa only [tile_cell f h hx]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

def jac : ℝ≥0∞ := ENNReal.ofReal |((64:ℝ)^Module.finrank ℝ P)⁻¹|
theorem centeredMeasure : Measure.map centered (volume : Measure P) = jac • volume := by
  have h : centered = (fun x : P => x+(fun _ => (1/2:ℝ))) ∘ (fun x : P => (64:ℝ) • x) := rfl
  have m1 : Measurable (fun x : P => x+(fun _ => (1/2:ℝ))) := measurable_id.add measurable_const
  have m2 : Measurable (fun x : P => (64:ℝ) • x) := measurable_const.smul measurable_id
  rw [h,←Measure.map_map m1 m2,
    Measure.map_addHaar_smul volume (by norm_num : (64:ℝ) ≠ 0),Measure.map_smul,map_add_right_eq_self]; rfl

theorem centeredMass (f : P → ℂ) (hf : Continuous f) :
    (∫⁻ x : P, ‖f (centered x)‖ₑ^2) = jac * ∫⁻ x : P, ‖f x‖ₑ^2 := by
  rw [← lintegral_map (hf.enorm.measurable.pow_const 2) continuous_centered.measurable,
    centeredMeasure,lintegral_smul_measure]; rfl

theorem sq_to_integral (f : Field) : ENNReal.ofReal (integralSq f) = ∫⁻ z : Torus, ‖f z‖ₑ^2 := by
  have h : Integrable (fun z : Torus => ‖f z‖^2) :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integralSq,ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

#print axioms torus_cell_measure
#print axioms centeredMass
#print axioms tileMass
end
end Schlafli.SeeleyNewtonTorus
