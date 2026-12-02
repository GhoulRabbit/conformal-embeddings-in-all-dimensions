import Schlafli.SeeleyProductNorm
import Schlafli.SeeleyParameters

namespace Schlafli.SeeleyInterval
open SeeleyExtension SeeleyParameters MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem halfZero (f : ℝ → E) (hf : Continuous f) {A : ℝ} (bd : ∀ y, ‖f y‖ ≤ A) :
    eLpNorm (extend f) 2 volume ≤ (1+ENNReal.ofReal (C 0))*eLpNorm f 2 μpos := by
  let v := extend f
  have cv : Continuous v := continuousHalf (fun _ y => f y) id (hf.comp continuous_snd) continuous_id (fun _ => bd)
  have split : v = (Ici 0).indicator v + (Iio 0).indicator v := by
    funext x; by_cases hx : 0 ≤ x <;> simp [hx,not_lt.mpr,Set.indicator,lt_of_not_ge,Pi.add_apply] <;> grind
  have pos : eLpNorm v 2 μpos = eLpNorm f 2 μpos := by
    apply eLpNorm_congr_ae; apply (ae_restrict_iff' measurableSet_Ici).mpr
    exact Eventually.of_forall fun x hx => if_pos hx
  let ν := volume.restrict (Iio (0:ℝ))
  have eq : eLpNorm v 2 ν = eLpNorm (reflected f 0) 2 ν := by
    apply eLpNorm_congr_ae; apply (ae_restrict_iff' measurableSet_Iio).mpr
    exact Eventually.of_forall fun x hx => if_neg (not_le.mpr hx)
  have neg := reflectedLp f hf (p:=2) (by norm_num) bd 0
  have less := eLpNorm_mono_measure (p:=2) (reflected f 0)
    (Measure.restrict_mono_set volume (Iio_subset_Iic_self : Iio (0:ℝ) ⊆ Iic 0))
  calc
    _ = eLpNorm ((Ici 0).indicator v + (Iio 0).indicator v) 2 volume := congrArg (fun g => eLpNorm g 2 volume) split
    _ ≤ _ := eLpNorm_add_le (cv.aestronglyMeasurable.indicator measurableSet_Ici)
      (cv.aestronglyMeasurable.indicator measurableSet_Iio) (by norm_num)
    _ ≤ _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iio,add_mul,one_mul]
      exact add_le_add pos.le (eq.le.trans (less.trans neg))

private theorem cutoffZero (w : ℝ → ℝ) (f : ℝ → E) (hb : ∀ t, ‖w t‖ ≤ 1)
    (h0 : ∀ t, 1 < t → w t = 0) : eLpNorm (fun t => w t • f t) 2 μpos ≤ eLpNorm f 2 μunit := by
  calc
    _ ≤ eLpNorm ((Icc 0 1).indicator f) 2 μpos := by
      apply eLpNorm_mono_ae; apply (ae_restrict_iff' measurableSet_Ici).mpr
      refine Eventually.of_forall fun t ht => ?_
      by_cases h : t ≤ 1
      · rw [indicator_of_mem (show t ∈ Icc 0 1 from ⟨ht,h⟩)]
        exact (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb _))
      · rw [h0 _ (lt_of_not_ge h),zero_smul,norm_zero]; exact norm_nonneg _
    _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc,
      μpos,Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_left.mpr Icc_subset_Ici_self]

theorem zeroContinuous (f : ℝ → E) (hf : Continuous f) :
    eLpNorm (interval f) 2 volume ≤ (2*(1+ENNReal.ofReal (C 0)))*eLpNorm f 2 μunit := by
  let u := fun t => left t • f t
  let v := fun t => right t • f (1-t)
  have cr : Continuous R := continuous_const.sub continuous_id
  have cu : Continuous u := leftSmooth.continuous.smul hf
  have cv : Continuous v := rightSmooth.continuous.smul (hf.comp cr)
  have bp {g : ℝ → E} (hg : Continuous g) (z : ∀ x, x ≤ -1 ∨ 1 ≤ x → g x=0) : ∃ A : ℝ, ∀ x, ‖g x‖ ≤ A := by
    obtain ⟨A,b⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max 0 A, fun x => ?_⟩
    by_cases h : x ∈ Icc (-1:ℝ) 1
    · exact (b x h).trans (le_max_right _ _)
    · have q : x ≤ -1 ∨ 1 ≤ x := by by_contra! a; exact h ⟨a.1.le,a.2.le⟩
      rw [z x q,norm_zero]; exact le_max_left _ _
  obtain ⟨A,bu⟩ := bp cu (fun t h => by simp [u,(cutAway _ h).1])
  obtain ⟨B,bv⟩ := bp cv (fun t h => by simp [v,(cutAway _ h).2])
  have cu' : Continuous (extend u) := continuousHalf (fun _ y=>u y) id (cu.comp continuous_snd) continuous_id (fun _=>bu)
  have cv' : Continuous (extend v) := continuousHalf (fun _ y=>v y) id (cv.comp continuous_snd) continuous_id (fun _=>bv)
  let D := 1 + ENNReal.ofReal (C 0)
  have a := (halfZero u cu bu).trans (mul_le_mul_left'
    (cutoffZero left f (fun t=>(cutoffNorm t).1) (fun t h=>(cutAway _ (.inr h.le)).1)) D)
  have b := (halfZero v cv bv).trans (mul_le_mul_left'
    (cutoffZero right (f ∘ R) (fun t=>(cutoffNorm t).2) (fun t h=>(cutAway _ (.inr h.le)).2)) D)
  rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable reflectUnit] at b
  change eLpNorm (extend u + (extend v) ∘ R) 2 volume ≤ _
  refine (eLpNorm_add_le cu'.aestronglyMeasurable (cv'.comp cr).aestronglyMeasurable (by norm_num)).trans ?_
  rw [eLpNorm_comp_measurePreserving cv'.aestronglyMeasurable reflectMeasure,two_mul,add_mul]
  exact add_le_add a b

#print axioms zeroContinuous
end
end Schlafli.SeeleyInterval
