import Schlafli.NewtonTorusSmoothing
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Schlafli.NewtonPointwise
open UnitAddTorus NewtonFourierTail NewtonTorusSmoothing
noncomputable section
private def factor (n : ℤ) : ℝ := ((1 + |(n:ℝ)|)^2)⁻¹
private theorem hf : Summable factor := by
  have h := (Real.summable_nat_pow_inv (p:=2)).mpr (by decide)
  have h' := h.comp_injective Nat.succ_injective
  apply Summable.of_nat_of_neg
  · simpa [Function.comp_def,factor,add_comm] using h'
  · simpa [Function.comp_def,factor,add_comm] using h'

private def index (k : Mode) : ℤ × ℤ × ℤ := (k 0,k 1,k 2)
private theorem inj : Function.Injective index := by
  intro a b h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun x : ℤ × ℤ × ℤ => x.2.1) h
  · exact congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h

private theorem wpos (k : Mode) : 0 < weight k := by unfold weight; positivity

private theorem major (k : Mode) : (1/(weight k)^3)^2 ≤ factor (k 0)*(factor (k 1)*factor (k 2)) := by
  let b (i : Fin 3) := 1 + |(k i : ℝ)|
  have h (i : Fin 3) : b i ≤ weight k := by
    unfold b weight
    gcongr
    exact Finset.single_le_sum (f:=fun j => |(k j : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hp (i : Fin 3) : 0 < b i := by dsimp [b]; positivity
  have mul : b 0 * (b 1 * b 2) ≤ (weight k)^3 := by
    rw [pow_succ,pow_two,mul_assoc]
    gcongr <;> first | exact h _ | exact (hp _).le | exact weight_nonneg _
  have cmp := (one_div_le_one_div_of_le (show 0 < b 0*(b 1*b 2) by positivity) mul)
  refine (pow_le_pow_left₀ (div_nonneg (by norm_num) (pow_nonneg (weight_nonneg k) 3)) cmp 2).trans_eq ?_
  simp [factor,b,one_div,mul_pow,mul_comm,mul_left_comm,mul_assoc]

theorem summable_inv_weight : Summable (fun k : Mode => (1/(weight k)^3)^2) := by
  have hp : 0 ≤ factor := fun n => by dsimp [factor]; positivity
  have h2 := hf.mul_of_nonneg hf hp hp
  have h3 := hf.mul_of_nonneg h2 hp (fun n => mul_nonneg (hp _) (hp _))
  exact (h3.comp_injective inj).of_nonneg_of_le (fun k => sq_nonneg _) major

def embeddingConstant := Real.sqrt (∑' k : Mode, (1/(weight k)^3)^2)

theorem uniform (f : Field) (h : Summable (mass 3 (coeff f))) (x : Torus) :
    ‖f x‖ ≤ embeddingConstant * normAt 3 f := by
  classical
  have finite (s : Finset Mode) : ∑ k ∈ s, ‖coeff f k‖ ≤ embeddingConstant * normAt 3 f := by
    let a (k : Mode) := 1/(weight k)^3
    let b (k : Mode) := (weight k)^3 * ‖coeff f k‖
    have split (k : Mode) : ‖coeff f k‖ = a k * b k := by
      dsimp [a,b]; field_simp [(wpos k).ne']
    calc
      _ = ∑ k ∈ s, a k*b k := Finset.sum_congr rfl fun k _ => split k
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans (mul_le_mul
        (Real.sqrt_le_sqrt (summable_inv_weight.sum_le_tsum s (fun k _ => sq_nonneg _)))
        (Real.sqrt_le_sqrt (h.sum_le_tsum s (fun k _ => sq_nonneg _)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs := summable_of_sum_le (fun k => norm_nonneg (coeff f k)) finite
  have series := hasSum_mFourier_series_apply_of_summable (d:=Fin 3) (f:=f) hs.of_norm x
  rw [← series.tsum_eq]
  have hn (k : Mode) : ‖mFourierCoeff f k • mFourier k x‖ = ‖coeff f k‖ := by
    rw [norm_smul]
    have mod1 : ‖mFourier k x‖ = 1 := by
      simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]
    simp [mod1,coeff]
  refine (norm_tsum_le_tsum_norm (by simpa only [hn] using hs)).trans ?_
  simp only [hn]
  exact hs.tsum_le_of_sum_le finite

theorem uniform_of_ge {j : ℕ} (hj : 3 ≤ j) (f : Field) (h : Summable (mass j (coeff f))) (x : Torus) :
    ‖f x‖ ≤ embeddingConstant * normAt j f := by
  have mono (k : Mode) : mass 3 (coeff f) k ≤ mass j (coeff f) k := by
    have one : 1 ≤ weight k := by
      unfold weight
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    unfold mass
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (weight_nonneg _) _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one hj) (norm_nonneg _)) 2
  have h3 := h.of_nonneg_of_le (fun k => sq_nonneg _) mono
  exact (uniform f h3 x).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (h3.tsum_le_tsum mono h)) (Real.sqrt_nonneg _))

/-- A componentwise H^j residual bound controls the metric error on every
ordered pair of physical tangent vectors, with a constant independent of
the stage and of the point on the torus. -/
theorem metric_residual {j : ℕ} (hj : 3 ≤ j) (F : Fin 3 → Fin 3 → Field)
    (h : ∀ i k, Summable (mass j (coeff (F i k)))) {ε : ℝ}
    (he : ∀ i k, normAt j (F i k) ≤ ε) (x : Torus) (p q : Fin 3 → ℝ) :
    |∑ i, ∑ k, (F i k x).re * p i * q k| ≤
      (embeddingConstant * ((∑ i, |p i|) * (∑ k, |q k|))) * ε := by
  have comp (i k : Fin 3) : |(F i k x).re| ≤ embeddingConstant*ε :=
    (Complex.abs_re_le_norm _).trans ((uniform_of_ge hj _ (h i k) _).trans
      (mul_le_mul_of_nonneg_left (he i k) (Real.sqrt_nonneg _)))
  calc
    _ ≤ ∑ i, ∑ k, |(F i k x).re * p i * q k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ k, (embeddingConstant*ε)*|p i| * |q k| := by
      apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro k _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (comp i k) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

#print axioms summable_inv_weight
#print axioms uniform
#print axioms metric_residual
end
end Schlafli.NewtonPointwise
