import Schlafli.SeeleyProductZero
import Schlafli.SeeleyPureBox
import Mathlib.MeasureTheory.Constructions.Pi

namespace Schlafli.SeeleyCube
open MeasureTheory Filter SeeleyInterval SeeleyParameters
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def marginal (s : Finset (Fin 3)) (i : Fin 3) : Measure ℝ := if i∈s then volume else μunit
instance (s : Finset (Fin 3)) (i : Fin 3) : SigmaFinite (marginal s i) := by
  unfold marginal; split <;> infer_instance
def boxMeasure (s : Finset (Fin 3)) : Measure P := Measure.pi (marginal s)
def other (s : Finset (Fin 3)) (i : Fin 3) : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun j => marginal s (i.succAbove j))
instance (s : Finset (Fin 3)) (i : Fin 3) : SigmaFinite (other s i) := by unfold other; infer_instance

theorem other_insert (s : Finset (Fin 3)) (i : Fin 3) : other (insert i s) i = other s i := by
  unfold other marginal; congr 1; funext j; simp [Fin.succAbove_ne]

def insertPoint (i : Fin 3) (p : (Fin 2 → ℝ) × ℝ) : P := i.insertNth p.2 p.1
theorem insertMeasurable (i : Fin 3) : Measurable (insertPoint i) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.measurable.comp measurable_swap

theorem sliceMeasure (s : Finset (Fin 3)) (i : Fin 3) (g : P → ℝ≥0∞) (h : Measurable g) :
    ∫⁻ x, g x ∂boxMeasure s = ∫⁻ p, g (insertPoint i p) ∂(other s i).prod (marginal s i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have a := (measurePreserving_piFinSuccAbove (marginal s) i).symm e
  exact ((a.comp Measure.measurePreserving_swap).lintegral_comp h).symm

def massBox (s : Finset (Fin 3)) (g : P → E) : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ^2 ∂boxMeasure s

theorem L2sq {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (v : Y → E) :
    (eLpNorm v 2 ν)^2 = ∫⁻ t, ‖v t‖ₑ^2 ∂ν := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (f:=v) (μ:=ν) (p:=(2:ℝ≥0)) (by norm_num))

theorem axis_zero_bound (s : Finset (Fin 3)) (i : Fin 3) (hi : i ∉ s)
    (g : P → E) (hg : Continuous g) {A : ℝ} (b : ∀ x, ‖g x‖ ≤ A) :
    massBox (insert i s) (axis i g) ≤ (2*(1+ENNReal.ofReal (SeeleyExtension.C 0)))^2 * massBox s g := by
  let D := 2*(1+ENNReal.ofReal (SeeleyExtension.C 0))
  have fin : D^2 ≠ ⊤ := (ENNReal.pow_lt_top
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.ofReal_lt_top⟩)) : D^2 < ⊤).ne
  have ca : Continuous (axis i g) := continuousInterval _ _ (hg.comp (continuous_update i))
    (continuous_apply i) (fun x y => b _)
  have ma : Measurable (fun x => ‖axis i g x‖ₑ^2) := ca.enorm.measurable.pow_const _
  have mg : Measurable (fun x => ‖g x‖ₑ^2) := hg.enorm.measurable.pow_const _
  unfold massBox
  rw [sliceMeasure _ i _ ma,sliceMeasure _ i _ mg,other_insert]
  simp only [marginal,Finset.mem_insert_self,if_true,hi,if_false]
  have ca' : Measurable (fun p => ‖axis i g (insertPoint i p)‖ₑ^2) := ma.comp (insertMeasurable i)
  have cg' : Measurable (fun p => ‖g (insertPoint i p)‖ₑ^2) := mg.comp (insertMeasurable i)
  change _ ≤ D^2 * _
  rw [lintegral_prod _ ca'.aemeasurable,lintegral_prod _ cg'.aemeasurable,← lintegral_const_mul' _ _ fin]
  apply lintegral_mono; intro y
  have cy : Continuous (fun t : ℝ => g (i.insertNth t y)) := by
    apply hg.comp
    exact Continuous.finInsertNth i continuous_id continuous_const
  have h := pow_le_pow_left' (zeroContinuous (fun t : ℝ => g (i.insertNth t y)) cy) 2
  simp only [mul_pow,L2sq] at h
  simpa only [insertPoint,axis,Fin.update_insertNth,Fin.insertNth_apply_same,D,mul_pow] using h

#print axioms axis_zero_bound
end
end Schlafli.SeeleyCube
