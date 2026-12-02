import Schlafli.SeeleyInterval
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Schlafli.SeeleyInterval
open SeeleyExtension MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev μunit : Measure ℝ := volume.restrict (Icc 0 1)
theorem order (j : ℕ) : (j : WithTop ℕ∞) < (↑(⊤:ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast ENat.coe_lt_top j

def R (t : ℝ) := 1-t
theorem reflectMeasure : MeasurePreserving R volume volume := by
  have neg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_neg,?_⟩
    simpa using (Real.map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num))
  simpa only [R,Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) 1).comp neg
theorem reflectUnit : MeasurePreserving R μunit μunit := by
  have pre : R ⁻¹' Icc 0 1=Icc 0 1 := by
    ext x; change (0≤1-x ∧ 1-x≤1) ↔ (0≤x ∧ x≤1); constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have a := reflectMeasure.restrict_preimage_emb (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding (Icc 0 1)
  rwa [pre] at a

theorem derivativeReflect (f : ℝ → E) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (f ∘ R) x = (-1:ℝ)^n • iteratedDeriv n f (R x) := by
  change iteratedDeriv n (fun x => f (1-x)) x = _
  simp only [R,sub_eq_add_neg]
  rw [iteratedDeriv_comp_neg n (fun x => f (1+x)),iteratedDeriv_comp_const_add]

theorem normReflect (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (μ : Measure ℝ)
    (hμ : MeasurePreserving R μ μ) :
    eLpNorm (iteratedDeriv n (f ∘ R)) 2 μ = eLpNorm (iteratedDeriv n f) 2 μ := by
  have h : iteratedDeriv n (f ∘ R) = ((-1:ℝ)^n) • ((iteratedDeriv n f) ∘ R) := funext (derivativeReflect f n)
  rw [h,eLpNorm_const_smul,← ofReal_norm_eq_enorm,norm_pow,norm_neg,norm_one,one_pow,ENNReal.ofReal_one,one_mul]
  exact eLpNorm_comp_measurePreserving ((hf.continuous_iteratedDeriv n (order n).le).aestronglyMeasurable) hμ

theorem jet_bound {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ A : ℝ, ∀ x, ‖iteratedDeriv k f x‖ ≤ A := by
  obtain ⟨A,h⟩ := (hc.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (order k).le).continuousOn
  refine ⟨max A 0, fun x => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ k f)
  · exact (h x hx).trans (le_max_left _ _)
  · have hz : iteratedFDeriv ℝ k f x=0 := by by_contra hn; exact hx (subset_closure hn)
    rw [hz,norm_zero]; exact le_max_right _ _

theorem fullHalf (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    eLpNorm (iteratedDeriv k (extend f)) 2 volume ≤
      (1+ENNReal.ofReal (C k))*eLpNorm (iteratedDeriv k f) 2 μpos := by
  choose A b using jet_bound hf hc
  have p (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
    rw [iteratedDeriv_succ]; exact (hf.differentiable_iteratedDeriv j (order j) x).hasDerivAt
  let v := iteratedDeriv k (extend f)
  have h := smooth_extension (fun j => iteratedDeriv j f) p A b
  have cv : Continuous v := by simpa only [iteratedDeriv_zero] using h.1.continuous_iteratedDeriv k (order k).le
  have branch : v = glued (iteratedDeriv k f) k := by simpa only [iteratedDeriv_zero] using h.2 k
  have split : v = (Ici 0).indicator v + (Iio 0).indicator v := by
    funext x; by_cases hx : 0 ≤ x <;> simp [hx,not_lt.mpr,Set.indicator,lt_of_not_ge,Pi.add_apply] <;> grind
  have pos : eLpNorm v 2 μpos = eLpNorm (iteratedDeriv k f) 2 μpos := by
    apply eLpNorm_congr_ae
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    exact Eventually.of_forall fun x hx => by rw [branch]; exact if_pos hx
  have neg := extendedSobolev (fun j => iteratedDeriv j f) p A b k
  simp only [iteratedDeriv_zero] at neg
  have less := eLpNorm_mono_measure (p:=2) v
    (Measure.restrict_mono_set volume (Iio_subset_Iic_self : Iio (0:ℝ) ⊆ Iic 0))
  calc
    _ = eLpNorm ((Ici 0).indicator v + (Iio 0).indicator v) 2 volume := congrArg (fun g => eLpNorm g 2 volume) split
    _ ≤ _ := eLpNorm_add_le (cv.aestronglyMeasurable.indicator measurableSet_Ici)
      (cv.aestronglyMeasurable.indicator measurableSet_Iio) (by norm_num)
    _ ≤ _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iio,add_mul,one_mul]
      exact add_le_add (le_of_eq pos) (less.trans neg)

set_option maxHeartbeats 800000 in
/-- Multiplication by a fixed smooth compactly supported cutoff has no
loss in interval Sobolev order. The coefficients depend only on the cutoff,
the order and its derivatives on [0,1]. -/
theorem cutoffLp (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (supp : ∀ x, 1 < x → w x=0)
    (k : ℕ) : ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ (f : ℝ → E), ContDiff ℝ ∞ f →
      eLpNorm (iteratedDeriv k (fun x => w x • f x)) 2 μpos ≤
      D*∑ j ∈ Finset.range (k+1), eLpNorm (iteratedDeriv j f) 2 μunit := by
  choose A b using fun j : ℕ => (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    ((hw.continuous_iteratedDeriv j (order j).le).continuousOn)
  let c (j : ℕ) := (k.choose j : ℝ)*max 0 (A j)
  let D := ∑ j ∈ Finset.range (k+1), ENNReal.ofReal (c j)
  have nn (j : ℕ) : 0 ≤ c j := mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  refine ⟨D,ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top),fun f hf => ?_⟩
  let v := iteratedDeriv k (fun x => w x • f x)
  have zero (x : ℝ) (hx : 1 < x) : v x=0 := by
    have eq : (fun z => w z • f z) =ᶠ[𝓝 x] (0 : ℝ → E) := by
      filter_upwards [lt_mem_nhds hx] with z hz; simp [supp z hz]
    rw [show v x = iteratedDeriv k (0 : ℝ → E) x from eq.iteratedDeriv_eq k]
    have z (j : ℕ) : iteratedDeriv j (0 : ℝ → E) = 0 := by
      induction j with
      | zero => exact iteratedDeriv_zero
      | succ j ih => rw [iteratedDeriv_succ,ih]; funext y; exact deriv_const y (0:E)
    rw [z]; rfl
  have ind : v =ᵐ[μpos] (Icc 0 1).indicator v := by
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    refine Eventually.of_forall fun x hx => ?_
    by_cases hx' : x ≤ 1
    · exact (indicator_of_mem (show x ∈ Icc 0 1 from ⟨hx,hx'⟩) v).symm
    · simp [indicator_of_not_mem (show x ∉ Icc 0 1 from fun h => hx' h.2),zero x (lt_of_not_ge hx')]
  have eq : eLpNorm v 2 μpos=eLpNorm v 2 μunit := by
    calc
      _ = eLpNorm ((Icc 0 1).indicator v) 2 μpos := eLpNorm_congr_ae ind
      _ = _ := by rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc,
      μpos,Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_left.mpr Icc_subset_Ici_self]
  rw [show iteratedDeriv k (fun x => w x • f x)=v from rfl,eq]
  let u (j : ℕ) : ℝ → ℝ := c j • (fun x => ‖iteratedDeriv (k-j) f x‖)
  have bound : eLpNorm v 2 μunit ≤ eLpNorm (∑ j ∈ Finset.range (k+1), u j) 2 μunit := by
    apply eLpNorm_mono_ae_real
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    refine Eventually.of_forall fun x hx => ?_
    have z := norm_iteratedFDeriv_smul_le hw hf x (order k).le
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at z
    refine z.trans ?_
    rw [Finset.sum_apply]; apply Finset.sum_le_sum; intro j _
    change _ ≤ c j * ‖iteratedDeriv (k-j) f x‖
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b j x hx).trans (le_max_right _ _))
      (Nat.cast_nonneg _)) (norm_nonneg _)
  have meas (j : ℕ) : AEStronglyMeasurable (u j) μunit :=
    ((hf.continuous_iteratedDeriv (k-j) (order _).le).norm.const_smul (c j)).aestronglyMeasurable
  refine bound.trans ((eLpNorm_sum_le (p:=2) (f:=u) (fun j _ => meas j) (by norm_num)).trans ?_)
  rw [show D=∑ j ∈ Finset.range (k+1), ENNReal.ofReal (c j) from rfl,Finset.sum_mul]
  apply Finset.sum_le_sum; intro j hj
  change eLpNorm (c j • (fun x => ‖iteratedDeriv (k-j) f x‖)) 2 μunit ≤ _
  rw [eLpNorm_const_smul,eLpNorm_norm,← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (nn j)]
  exact mul_le_mul_left' (Finset.single_le_sum (fun l _ => zero_le (eLpNorm (iteratedDeriv l f) 2 μunit))
    (Finset.mem_range.mpr (by omega : k-j<k+1))) _

#print axioms fullHalf
#print axioms cutoffLp
end
end Schlafli.SeeleyInterval


