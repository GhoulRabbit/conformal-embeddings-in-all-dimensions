import Schlafli.DifferentiatedGalerkinNewtonGuard
import Schlafli.DifferentiatedGalerkinSeparated
import Schlafli.NewtonResidualScale

namespace Schlafli.DifferentiatedGalerkinPhysicalWeights
open Set ParameterVariation PhysicalGalerkin ThreeMovingPencil MovingMetricIdentity MovingEvolution
open ThreeMovingGeometry GeometricInputRegularity DifferentiatedGalerkinChartChosen DifferentiatedGalerkinMixedWords
open NewtonStageCoefficientGrowth NewtonPhysicalCoefficientEstimates GeometricJetForcing
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
attribute [local irreducible] ThreeMovingPencil.time ThreeMovingPencil.safeInv MovingEvolution.mix

abbrev Bdl := NewtonStageCoefficientGrowth.Bundle
abbrev admiss := NewtonStageCoefficientGrowth.domain

def mat : Entry→Bdl→ℝ
  | .first d i j => spatialEntry d i j
  | .lower i j => lowerEntry i j

def inverse (q r : Six) (v : Bdl) := (if q=Sum.inr 2 then -2*GeometricJetForcing.alpha v else 1) *
    safeInv (pivot v.1) q r

def divide (v : Bdl) := (2*GeometricJetForcing.alpha v)⁻¹

theorem true_guard (q : Bdl) (h : q∈admiss) : 2<(pivot q.1).det ∧ 4<(ThreeMovingPencil.time q.1).det :=
  interior_subset (s:={z : Jet | 2 < (pivot z).det ∧ 4 < (ThreeMovingPencil.time z).det}) h.1

open private Schlafli.NewtonPhysicalCoefficientEstimates.entry_smooth Schlafli.NewtonPhysicalCoefficientEstimates.main_smooth
  Schlafli.NewtonPhysicalCoefficientEstimates.low_smooth from Schlafli.NewtonPhysicalCoefficientEstimates

theorem mat_smooth (z : Entry) : ContDiffOn ℝ ∞ (mat z) admiss := by
  cases z with
  | first d i j => exact Schlafli.NewtonPhysicalCoefficientEstimates.entry_smooth _ Schlafli.NewtonPhysicalCoefficientEstimates.main_smooth d i j
  | lower i j => exact Schlafli.NewtonPhysicalCoefficientEstimates.entry_smooth _ Schlafli.NewtonPhysicalCoefficientEstimates.low_smooth 0 i j

private theorem alpha_smooth : ContDiff ℝ ∞ GeometricJetForcing.alpha :=
  contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul contDiff_snd)

theorem divide_smooth : ContDiffOn ℝ ∞ divide admiss :=
  (contDiffOn_const.mul alpha_smooth.contDiffOn).inv (fun v hv => mul_ne_zero (by norm_num) hv.2.ne')

open private Schlafli.GeometricInputRegularity.inv_entries from Schlafli.GeometricInputRegularity

theorem inverse_smooth (q r : Six) : ContDiffOn ℝ ∞ (inverse q r) admiss := by
  have h₀ : ContDiffOn ℝ ∞ (fun v : Bdl => v.1.1) NewtonStageCoefficientGrowth.domain := (contDiff_fst.comp contDiff_fst).contDiffOn
  have h₁ (l : Fin 2) (i p : Fin 3) : ContDiffOn ℝ ∞ (fun v : Bdl => v.1.2.1 l i p) NewtonStageCoefficientGrowth.domain :=
    ((contDiff_apply ℝ ℝ p).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ l).comp
      (contDiff_snd.fst.comp contDiff_fst)))).contDiffOn
  have h₂ (l : Fin 2) (i p k : Fin 3) : ContDiffOn ℝ ∞ (fun v : Bdl => v.1.2.2 l i p k) NewtonStageCoefficientGrowth.domain :=
    ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ _ p).comp ((contDiff_apply ℝ _ i).comp
      ((contDiff_apply ℝ _ l).comp (contDiff_snd.snd.comp contDiff_fst))))).contDiffOn
  have hm (p q : Fin 3) : ContDiffOn ℝ ∞ (fun x => met x.1 p q) NewtonStageCoefficientGrowth.domain := by
    unfold met
    have sumS : ContDiffOn ℝ ∞ (fun x => ∑ k, x.1.2.1 0 p k*x.1.2.1 0 q k) NewtonStageCoefficientGrowth.domain :=
      ContDiffOn.sum fun k _ => (h₁ 0 p k).mul (h₁ 0 q k)
    exact contDiffOn_const.add (h₀.mul (((((h₁ 0 p q).add (h₁ 0 q p)).add
      ((h₁ 1 p 0).mul (h₁ 1 q 0))).add ((h₁ 1 p 1).mul (h₁ 1 q 1))).add (h₀.mul sumS)))
  have hn (p q k : Fin 3) : ContDiffOn ℝ ∞ (fun x => normalRow x.1 p q k) NewtonStageCoefficientGrowth.domain := by
    unfold normalRow; split <;> first | exact hm _ _ | exact h₂ _ _ _ _
  have pivotS (p q : Six) : ContDiffOn ℝ ∞ (fun x => pivot x.1 p q) NewtonStageCoefficientGrowth.domain := by
    rcases p with p|p <;> rcases q with q|q
    · exact contDiffOn_const.add (h₀.mul (h₁ 0 p q))
    · change ContDiffOn ℝ ∞ (fun x => if q.val=2 then (0:ℝ) else x.1.2.1 1 p q) NewtonStageCoefficientGrowth.domain
      split <;> first | exact contDiffOn_const | exact h₁ _ _ _
    · exact h₀.mul (h₂ 0 p p q)
    · exact hn p p q
  have iv := Schlafli.GeometricInputRegularity.inv_entries (fun x : Bdl => pivot x.1) pivotS
    (fun x hx => by linarith [(true_guard x hx).1]) q r
  apply ContDiffOn.mul _ iv
  by_cases h : q=Sum.inr 2
  · simpa only [if_pos h] using (contDiffOn_const.mul alpha_smooth.contDiffOn :
      ContDiffOn ℝ ∞ (fun v : Bdl => -2*GeometricJetForcing.alpha v) admiss)
  · simpa only [if_neg h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Bdl => (1:ℝ)) admiss)

theorem mat_eq (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (z : Entry) :
    mat z ∘ (fun x => (actualJet s u v x,w x)) = matrix s u v z := by
  cases z with
  | first d i j => fin_cases d <;> rfl
  | lower i j => rfl

theorem inverse_eq (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (q r : Six) :
    inverse q r ∘ (fun x => (actualJet s u v x,w x)) = ActualReconstructionBounds.coefficient s u v w q r := rfl

theorem divide_eq (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) (j : Fin 3) :
    (fun x => (divide (actualJet s u v x,w x)) * e x j j) =
      fun x => PhysicalRightInverse.datum s w e x j j := by
  funext x; change (2*(1+s*w x))⁻¹*e x j j = e x j j/(2*(1+s*w x))
  rw [div_eq_mul_inv,mul_comm]

#print axioms inverse_smooth
end
end Schlafli.DifferentiatedGalerkinPhysicalWeights
