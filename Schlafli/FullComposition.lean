import Schlafli.FourierCoupling

namespace Schlafli.FullComposition
open FourierCoupling Filter
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- In both terms the second component of c is the actual intermediate mode. -/
def leftCell (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) (c : Channel) :=
  (qCell H m c.2).comp (lCell A c.1 c.2 k)

def rightCell (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) (c : Channel) :=
  (ContinuousLinearMap.adjoint (lCell A c.1 c.2 m)).comp (qCell H c.2 k)

private def shift (k : Freq) : Channel ≃ Channel where
  toFun c := (c.1, k+c.2)
  invFun c := (c.1, c.2-k)
  left_inv := by rintro ⟨j,b⟩; dsimp; congr 1; abel
  right_inv := by rintro ⟨j,b⟩; dsimp; congr 1; abel

private def reflect (m : Freq) : Channel ≃ Channel where
  toFun c := (c.1, m-c.2)
  invFun c := (c.1, m-c.2)
  left_inv := by rintro ⟨j,b⟩; dsimp; congr 1; abel
  right_inv := by rintro ⟨j,b⟩; dsimp; congr 1; abel

private theorem freq_bound (j : Fin 2) (b : Freq) : |freq j b| ≤ size b := by
  by_cases h : j=0 <;> simp [freq,h,size,abs_nonneg]

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem l_norm (A : Channel → Op E) (j : Fin 2) (n k : Freq) :
    ‖lCell A j n k‖ = |freq j k| * ‖A (j,n-k)‖ := by
  unfold lCell
  rw [norm_smul (Complex.I*(freq j k:ℂ)) (A (j,n-k)), norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul]

/-- Each composition is absolutely convergent before the two terms are
combined. Only summability of the coefficient norms and a uniform bound
on the symbol are used; principal cancellation is not a hypothesis. -/
theorem absolute (A : Channel → Op E) (H : Freq → Freq → Op E)
    (hA : Summable (fun c => ‖A c‖)) {C : ℝ} (hH : ∀ a k, ‖H a k‖ ≤ C)
    (m k : Freq) :
    Summable (fun c => ‖leftCell A H m k c‖) ∧
      Summable (fun c => ‖rightCell A H m k c‖) := by
  have hc : 0 ≤ C := (norm_nonneg (H 0 0)).trans (hH 0 0)
  have summ (t : Freq) := (hA.comp_injective (i := (shift t).symm) (shift t).symm.injective
    ).mul_left (C*size t)
  constructor
  · apply (summ k).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro c
    change ‖(qCell H m c.2).comp (lCell A c.1 c.2 k)‖ ≤ (C*size k)*‖A (c.1,c.2-k)‖
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [l_norm, mul_assoc]
    apply mul_le_mul (hH _ _) _ (by positivity) hc
    exact mul_le_mul_of_nonneg_right (freq_bound _ _) (norm_nonneg _)
  · apply (summ m).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro c
    change ‖(ContinuousLinearMap.adjoint (lCell A c.1 c.2 m)).comp (qCell H c.2 k)‖ ≤
      (C*size m)*‖A (c.1,c.2-m)‖
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [LinearIsometryEquiv.norm_map, l_norm, mul_comm _ ‖qCell H c.2 k‖, mul_assoc]
    apply mul_le_mul (hH _ _) _ (by positivity) hc
    exact mul_le_mul_of_nonneg_right (freq_bound _ _) (norm_nonneg _)

/-- Unfiltered inner sum defining QL+L*Q. The two changes of intermediate
index differ; both are bijective only on the unrestricted lattice. -/
theorem full_entry (A : Channel → Op E) (H : Freq → Freq → Op E)
    (hA : Summable (fun c => ‖A c‖)) {C : ℝ} (hH : ∀ a k, ‖H a k‖ ≤ C)
    (m k : Freq) :
    HasSum (fun c => leftCell A H m k c + rightCell A H m k c) (fullKernel A H m k) := by
  obtain ⟨hl,hr⟩ := absolute A H hA hH m k
  have l := hl.of_norm
  have r := hr.of_norm
  have ls : Summable (fun c => leftCell A H m k (shift k c)) := l.comp_injective (shift k).injective
  have rs : Summable (fun c => rightCell A H m k (reflect m c)) := r.comp_injective (reflect m).injective
  have eq (c : Channel) :
      leftCell A H m k (shift k c) + rightCell A H m k (reflect m c) =
        Complex.I • raw A H c m k := by
    simpa only [Finset.sum_singleton, kernel, leftCell, rightCell, shift, reflect] using
      (composition_entry ({c} : Finset Channel) A H m k)
  have tsum_eq : (∑' c, leftCell A H m k c) + (∑' c, rightCell A H m k c) = fullKernel A H m k := by
    rw [← (shift k).tsum_eq (leftCell A H m k), ← (reflect m).tsum_eq (rightCell A H m k),
      ← ls.tsum_add rs]
    simp only [eq, fullKernel, tsum_const_smul'']
  exact tsum_eq ▸ l.hasSum.add r.hasSum

/-- For two fixed external modes, the *same* intermediate window tends to
the full entry. A finite-window kernel is not identified with that limit. -/
theorem window_limit (A : Channel → Op E) (H : Freq → Freq → Op E)
    (hA : Summable (fun c => ‖A c‖)) {C : ℝ} (hH : ∀ a k, ‖H a k‖ ≤ C)
    (m k : Freq) :
    Tendsto (fun W : Finset Freq =>
      ∑ c ∈ Finset.univ ×ˢ W, (leftCell A H m k c + rightCell A H m k c))
      atTop (nhds (fullKernel A H m k)) := by
  classical
  have cofinal : Tendsto (fun W : Finset Freq => (Finset.univ : Finset (Fin 2)) ×ˢ W) atTop atTop := by
    apply tendsto_atTop.2
    intro F
    filter_upwards [eventually_ge_atTop (F.image Prod.snd)] with W hW
    intro c hc
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hW (Finset.mem_image_of_mem _ hc)⟩
  exact (full_entry A H hA hH m k).comp cofinal

/-- The hypotheses used in FourierCoupling.infinite_coupled_l2 already
supply both absolute-convergence bounds needed for the physical composition. -/
theorem from_symbol_bounds (A : Channel → Op E) (H : Freq → Freq → Op E)
    {v : Freq → ℝ} (hv : Bounds H v) (vs : Summable v) (asum : Summable (mass A))
    (m k : Freq) :
    HasSum (fun c => leftCell A H m k c + rightCell A H m k c) (fullKernel A H m k) ∧
    Tendsto (fun W : Finset Freq =>
      ∑ c ∈ Finset.univ ×ˢ W, (leftCell A H m k c + rightCell A H m k c))
      atTop (nhds (fullKernel A H m k)) := by
  have pos (a : Freq) : 0 ≤ v a := (norm_nonneg (H a 0)).trans (hv.value a 0)
  have bound (a k : Freq) : ‖H a k‖ ≤ ∑' d, v d :=
    (hv.value a k).trans (vs.le_tsum a (fun i _ => pos i))
  have as : Summable (fun c => ‖A c‖) := by
    apply (asum.comp_injective (reflect 0).injective).of_nonneg_of_le (fun c => norm_nonneg (A c))
    rintro ⟨j,b⟩
    change ‖A (j,b)‖ ≤ mass A (j,0-b)
    simp only [zero_sub, mass, adjCoeff, neg_neg, LinearIsometryEquiv.norm_map]
    have hs : 0 ≤ size (-b) := by unfold size; positivity
    nlinarith only [mul_nonneg hs (norm_nonneg (A (j,-b))), mul_nonneg hs (norm_nonneg (A (j,b)))]
  exact ⟨full_entry A H as bound m k, window_limit A H as bound m k⟩

def filtered (σ : Freq → ℝ) (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) (c : Channel) :=
  (σ c.2 * σ k) • leftCell A H m k c + (σ m * σ c.2) • rightCell A H m k c

def commutators (σ : Freq → ℝ) (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) (c : Channel) :=
  ((σ c.2 - σ m)*σ k) • leftCell A H m k c +
  (σ m*(σ c.2 - σ k)) • rightCell A H m k c

/-- The finite filtered inner sum is exactly the principal kernel with the
two exterior multipliers, plus the *unrestricted* commutators. Their terms
outside W cancel the corresponding principal terms even when the input or
output is near the spectral boundary. -/
theorem finite_filtered_identity (A : Channel → Op E) (H : Freq → Freq → Op E)
    {v : Freq → ℝ} (hv : Bounds H v) (vs : Summable v) (asum : Summable (mass A))
    (m k : Freq) (σ : Freq → ℝ) (W : Finset Freq) (outside : ∀ n ∉ W, σ n = 0) :
    Summable (commutators σ A H m k) ∧
    ∑ c ∈ Finset.univ ×ˢ W, filtered σ A H m k c =
      (σ m*σ k) • fullKernel A H m k + ∑' c, commutators σ A H m k c := by
  classical
  have hf : HasSum (filtered σ A H m k) (∑ c ∈ Finset.univ ×ˢ W, filtered σ A H m k c) := by
    apply hasSum_sum_of_ne_finset_zero
    intro c hc
    have h : c.2 ∉ W := fun hn => hc (Finset.mem_product.mpr ⟨Finset.mem_univ _, hn⟩)
    simp [filtered, outside _ h]
  have principal := (from_symbol_bounds A H hv vs asum m k).1.const_smul (σ m*σ k)
  have eq (c : Channel) :
      filtered σ A H m k c - (σ m*σ k) • (leftCell A H m k c + rightCell A H m k c) =
        commutators σ A H m k c := by
    simp only [filtered, commutators, smul_add, sub_mul, mul_sub, sub_smul]
    abel
  have h := hf.sub principal
  simp only [eq] at h
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  abel

#print axioms absolute
#print axioms full_entry
#print axioms window_limit
#print axioms from_symbol_bounds
#print axioms finite_filtered_identity
end
end Schlafli.FullComposition
