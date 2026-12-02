import Schlafli.SeeleyIntervalOperator
import Mathlib.MeasureTheory.Measure.Prod

namespace Schlafli.SeeleyInterval
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem square_sum {ι : Type*} (s : Finset ι) (v : ι → ℝ≥0∞) :
    (∑ i ∈ s, v i)^2 ≤ (2*(s.card:ℝ≥0∞)) * ∑ i ∈ s, (v i)^2 := by
  have pair (i j : ι) : v i * v j ≤ v i^2 + v j^2 := by
    rcases le_total (v i) (v j) with a | b
    · exact (mul_le_mul_right' a (v j)).trans (by rw [← sq]; exact le_add_self)
    · exact (mul_le_mul_left' b (v i)).trans (by rw [← sq]; exact le_self_add)
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, v i * v j := by rw [sq,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (v i^2 + v j^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => pair i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
      ring

private theorem lpSq {α : Type*} [MeasurableSpace α] (μ : Measure α) (v : α → E) :
    (eLpNorm v 2 μ)^2 = ∫⁻ x, ‖v x‖ₑ^2 ∂μ := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (f:=v) (μ:=μ) (p:=(2:ℝ≥0)) (by norm_num))

def pureEnergy {X : Type*} [MeasurableSpace X] (μ : Measure X) (ν : Measure ℝ)
    (f : X → ℝ → E) (j : ℕ) : ℝ≥0∞ := ∫⁻ p : X × ℝ, ‖iteratedDeriv j (f p.1) p.2‖ₑ^2 ∂μ.prod ν

/-- Actual product-measure L² control of the k-th normal derivative over
arbitrary transverse measure spaces. In particular X may be the two
other coordinates of the Newton chart, with either restricted or ambient
Lebesgue measure. -/
theorem productDerivativeBound (k : ℕ) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ → E), (∀ x, ContDiff ℝ ∞ (f x)) →
    (∀ j, Measurable (fun p : X × ℝ => ‖iteratedDeriv j (f p.1) p.2‖ₑ^2)) →
    Measurable (fun p : X × ℝ => ‖iteratedDeriv k (interval (f p.1)) p.2‖ₑ^2) →
    pureEnergy μ volume (fun x => interval (f x)) k ≤
      C * ∑ j ∈ Finset.range (k+1), pureEnergy μ μunit f j := by
  obtain ⟨D,hD,bd⟩ := intervalDerivativeBound (E:=E) k
  let s := Finset.range (k+1)
  let C := D^2 * (2*(s.card:ℝ≥0∞))
  have fin : C < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top hD) (ENNReal.mul_lt_top (by norm_num) (by simp))
  refine ⟨C,fin,?_⟩
  intro X _ μ f hf hj hm
  let a (j : ℕ) (x : X) := ∫⁻ t : ℝ, ‖iteratedDeriv j (f x) t‖ₑ^2 ∂μunit
  have fg (j : ℕ) : Measurable (a j) := (hj j).lintegral_prod_right'
  have point (x : X) : (∫⁻ t : ℝ, ‖iteratedDeriv k (interval (f x)) t‖ₑ^2) ≤ C * ∑ j ∈ s, a j x := by
    rw [← lpSq]
    have h := pow_le_pow_left' (bd (f x) (hf x)) 2
    rw [mul_pow] at h
    refine h.trans ((mul_le_mul_left' (square_sum s (fun j => eLpNorm (iteratedDeriv j (f x)) 2 μunit)) (D^2)).trans_eq ?_)
    rw [← mul_assoc]; simp only [lpSq,a,C]
  rw [pureEnergy,lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ x, C * ∑ j ∈ s, a j x ∂μ := lintegral_mono point
    _ = C * ∑ j ∈ s, ∫⁻ x, a j x ∂μ := by
      rw [lintegral_const_mul' _ _ fin.ne,lintegral_finset_sum _ (fun j _ => fg j)]
    _ = _ := by
      congr 1; apply Finset.sum_congr rfl; intro j _
      exact (lintegral_prod _ (hj j).aemeasurable).symm

#print axioms productDerivativeBound
end
end Schlafli.SeeleyInterval
