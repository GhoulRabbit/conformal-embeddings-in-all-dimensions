import Schlafli.SeeleyIntervalNorm

namespace Schlafli.SeeleyInterval
open SeeleyExtension MeasureTheory Set
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem halfSmooth' (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (extend f) := by
  choose A b using jet_bound hf hc
  have p (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
    rw [iteratedDeriv_succ]; exact (hf.differentiable_iteratedDeriv j (order j) x).hasDerivAt
  simpa only [iteratedDeriv_zero] using (smooth_extension (fun j => iteratedDeriv j f) p A b).1

private theorem supportCut (w : ℝ → ℝ) (h : ∀ x, x ≤ -1 ∨ 1 ≤ x → w x=0) : HasCompactSupport w := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro x hx; by_contra hn; simp only [Set.mem_Icc,not_and_or,not_le] at hn
  exact hx (h x (hn.imp le_of_lt le_of_lt))

theorem intervalDerivativeBound (k : ℕ) : ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ (f : ℝ → E), ContDiff ℝ ∞ f →
    eLpNorm (iteratedDeriv k (interval f)) 2 volume ≤
      D*∑ j ∈ Finset.range (k+1), eLpNorm (iteratedDeriv j f) 2 μunit := by
  obtain ⟨A,ha,hA⟩ := cutoffLp (E:=E) left leftSmooth (fun x hx => (cutAway x (Or.inr hx.le)).1) k
  obtain ⟨B,hb,hB⟩ := cutoffLp (E:=E) right rightSmooth (fun x hx => (cutAway x (Or.inr hx.le)).2) k
  let c := 1+ENNReal.ofReal (C k)
  have hc : c<⊤ := ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.ofReal_lt_top⟩
  refine ⟨c*A+c*B,ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hc ha,ENNReal.mul_lt_top hc hb⟩,fun f hf => ?_⟩
  let g : ℝ → E := fun x => left x • f x
  let v : ℝ → E := fun x => right x • (f ∘ R) x
  have sR : ContDiff ℝ ∞ R := contDiff_const.sub contDiff_id
  have sg : ContDiff ℝ ∞ g := leftSmooth.smul hf
  have sv : ContDiff ℝ ∞ v := rightSmooth.smul (hf.comp sR)
  have cg : HasCompactSupport g := (supportCut left (fun x hx => (cutAway x hx).1)).smul_right
  have cv : HasCompactSupport v := (supportCut right (fun x hx => (cutAway x hx).2)).smul_right
  have G := halfSmooth' g sg cg
  have V := halfSmooth' v sv cv
  let F := (extend v) ∘ R
  have H := V.comp sR
  have derivative : iteratedDeriv k (interval f) = iteratedDeriv k (extend g) + iteratedDeriv k F := by
    funext x
    exact iteratedDeriv_add ((G.of_le (order k).le).contDiffAt) ((H.of_le (order k).le).contDiffAt)
  have a := (fullHalf g sg cg k).trans (mul_le_mul_left' (hA f hf) c)
  have b := (fullHalf v sv cv k).trans (mul_le_mul_left' (hB (f ∘ R) (hf.comp sR)) c)
  simp_rw [normReflect f hf _ μunit reflectUnit] at b
  rw [derivative]
  refine (eLpNorm_add_le ((G.continuous_iteratedDeriv k (order k).le).aestronglyMeasurable)
    ((H.continuous_iteratedDeriv k (order k).le).aestronglyMeasurable) (by norm_num)).trans ?_
  change _ + eLpNorm (iteratedDeriv k ((extend v) ∘ R)) 2 volume ≤ _
  rw [normReflect _ V k volume reflectMeasure,add_mul,mul_assoc,mul_assoc]
  exact add_le_add a b

/-- One operator and one finite constant for the whole Sobolev norm of
order k, for all smooth inputs, simultaneously at all k. -/
theorem intervalSobolev (k : ℕ) : ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ (f : ℝ → E), ContDiff ℝ ∞ f →
    (∑ i ∈ Finset.range (k+1), eLpNorm (iteratedDeriv i (interval f)) 2 volume) ≤
      D*∑ j ∈ Finset.range (k+1), eLpNorm (iteratedDeriv j f) 2 μunit := by
  choose A hA bound using fun i => intervalDerivativeBound (E:=E) i
  refine ⟨∑ i ∈ Finset.range (k+1), A i, ENNReal.sum_lt_top.mpr (fun i _ => hA i), fun f hf => ?_⟩
  rw [Finset.sum_mul]; apply Finset.sum_le_sum
  intro i hi
  refine (bound i f hf).trans (mul_le_mul_left' ?_ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => zero_le _)
  exact Finset.range_mono (by have := Finset.mem_range.mp hi; omega)

#print axioms intervalSobolev
end
end Schlafli.SeeleyInterval
