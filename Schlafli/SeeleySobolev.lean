import Schlafli.SeeleyExtension
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Schlafli.SeeleyExtension
open SeeleyMoments MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def μneg : Measure ℝ := volume.restrict (Iic 0)
def μpos : Measure ℝ := volume.restrict (Ici 0)

theorem reflectedMeasure {c : ℝ} (hc : 1 ≤ c) :
    Measure.map (fun x : ℝ => -c*x) μneg ≤ μpos := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  refine Measure.le_iff.mpr ?_
  intro A hA
  rw [Measure.map_apply (measurable_const_mul _) hA]
  unfold μneg μpos
  rw [Measure.restrict_apply ((measurable_const_mul _) hA),Measure.restrict_apply hA]
  have pre : (fun x : ℝ => -c*x) ⁻¹' A ∩ Iic 0 = (fun x : ℝ => -c*x) ⁻¹' (A ∩ Ici 0) := by
    ext x
    change ((_ ∈ A) ∧ x ≤ 0) ↔ ((_ ∈ A) ∧ 0 ≤ -c*x)
    simp only [neg_mul,neg_nonneg]
    apply and_congr_right; intro _
    exact ⟨mul_nonpos_of_nonneg_of_nonpos cp.le,fun h => le_of_not_gt (fun hx => (not_lt_of_ge h) (mul_pos cp hx))⟩
  rw [pre,Real.volume_preimage_mul_left (neg_ne_zero.mpr cp.ne')]
  refine (mul_le_mul_right' ?_ _).trans_eq (one_mul _)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_neg,abs_neg,abs_of_pos (inv_pos.mpr cp)]
  exact inv_le_one_of_one_le₀ hc

theorem reflectedSample {c : ℝ} (hc : 1 ≤ c) (f : ℝ → E) (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℝ => f (-c*x)) p μneg ≤ eLpNorm f p μpos := by
  have eq := eLpNorm_map_measure (μ:=μneg) (p:=p) hf.aestronglyMeasurable
    (measurable_const_mul (-c)).aemeasurable
  exact eq.symm.trans_le (eLpNorm_mono_measure f (reflectedMeasure hc))

private theorem row_cont (f : ℝ → E) (hf : Continuous f) (k n : ℕ) : Continuous (row f k n) :=
  continuous_finset_sum _ (fun j _ => (hf.comp (continuous_const.mul continuous_id)).const_smul _)

theorem rowLp (f : ℝ → E) (hf : Continuous f) {p : ℝ≥0∞} (hp : 1 ≤ p) (k n : ℕ) :
    eLpNorm (row f k n) p μneg ≤ ENNReal.ofReal (B k n)*eLpNorm f p μpos := by
  have repr : row f k n = ∑ j ∈ J n, (weight n j k) • (fun x : ℝ => f (-freq n j*x)) := by
    ext x; simp [row,Finset.sum_apply]
  rw [repr,← absWeight,ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _),Finset.sum_mul]
  refine (eLpNorm_sum_le (fun j _ => ((hf.comp (continuous_const.mul continuous_id)).const_smul
    (weight n j k)).aestronglyMeasurable) hp).trans ?_
  apply Finset.sum_le_sum; intro j _
  change eLpNorm ((weight n j k) • (fun x : ℝ => f (-freq n j*x))) p μneg ≤ _
  rw [eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_eq_abs]
  exact mul_le_mul_left' (reflectedSample (freq_one n j) f hf p) _

def C (k : ℕ) : ℝ := ∑' n, B k n

theorem reflectedLp (f : ℝ → E) (hf : Continuous f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A : ℝ} (bd : ∀ x, ‖f x‖ ≤ A) (k : ℕ) :
    eLpNorm (reflected f k) p μneg ≤ ENNReal.ofReal (C k)*eLpNorm f p μpos := by
  let S (n : ℕ) : ℝ → E := ∑ i ∈ Finset.range n, row f k i
  have sm (n : ℕ) : Continuous (S n) := by
    unfold S
    convert continuous_finset_sum (Finset.range n) (fun i _ => row_cont f hf k i) using 1
    funext x; simp only [Finset.sum_apply]
  have lim (x : ℝ) : Tendsto (fun n => S n x) atTop (𝓝 (reflected f k x)) := by
    have sr := ((absolute_moments k).mul_right A).of_norm_bounded _ (fun n =>
      row_norm f k n x (fun _ _ => bd _))
    simpa only [S,Finset.sum_apply,reflected] using sr.hasSum.tendsto_sum_nat
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (sm n).aestronglyMeasurable)
    (reflected f k) (Filter.Eventually.of_forall lim)).trans ?_
  apply Filter.liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro n
  have pos (m : ℕ) : 0 ≤ B k m := by rw [← absWeight]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have le := (absolute_moments k).sum_le_tsum (Finset.range n) (fun m _ => pos m)
  calc
    eLpNorm (S n) p μneg ≤ ∑ m ∈ Finset.range n, eLpNorm (row f k m) p μneg :=
      eLpNorm_sum_le (fun i _ => (row_cont f hf k i).aestronglyMeasurable) hp
    _ ≤ ∑ m ∈ Finset.range n, ENNReal.ofReal (B k m)*eLpNorm f p μpos :=
      Finset.sum_le_sum fun i _ => rowLp f hf hp k i
    _ = ENNReal.ofReal (∑ m ∈ Finset.range n, B k m)*eLpNorm f p μpos := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => pos m),Finset.sum_mul]
    _ ≤ _ := mul_le_mul_right' (ENNReal.ofReal_le_ofReal le) _

/-- The same operator controls the actual k-th derivatives on the opposite
half-line at every order without derivative loss. -/
theorem extendedSobolev (f : ℕ → ℝ → E) (df : ∀ k x, HasDerivAt (f k) (f (k+1) x) x)
    (A : ℕ → ℝ) (bd : ∀ k x, ‖f k x‖ ≤ A k) (k : ℕ) :
    eLpNorm (iteratedDeriv k (extend (f 0))) 2 μneg ≤ ENNReal.ofReal (C k)*eLpNorm (f k) 2 μpos := by
  rw [(smooth_extension f df A bd).2 k]
  have ae : glued (f k) k =ᵐ[μneg] reflected (f k) k := by
    apply (ae_restrict_iff' measurableSet_Iic).mpr
    exact Filter.Eventually.of_forall fun x hx => glued_neg (f k) k x hx
  rw [eLpNorm_congr_ae ae]
  exact reflectedLp _ (continuous_iff_continuousAt.mpr fun x => (df k x).continuousAt) (by norm_num) (bd k) k

#print axioms reflectedMeasure
#print axioms extendedSobolev
end
end Schlafli.SeeleyExtension


