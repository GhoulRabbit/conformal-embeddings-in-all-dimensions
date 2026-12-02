import Schlafli.TorusCoefficientDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Schlafli.TorusOperation
open Set MeasureTheory TorusCoefficientDecay
noncomputable section

private theorem wave_cont (k : ℤ) : Continuous (wave k) :=
  (map_continuous (fourier (-k))).comp (AddCircle.continuous_mk' _)

def character (p q : ℤ) (x y : ℝ) : ℂ := wave (-p) x * wave (-q) y

theorem character_unit (p q : ℤ) (x y : ℝ) : ‖character p q x y‖=1 := by
  rw [character,norm_mul,show ‖wave (-p) x‖=1 from Circle.norm_coe _,
    show ‖wave (-q) y‖=1 from Circle.norm_coe _,one_mul]

private theorem wave_shift (n p : ℤ) (x : ℝ) :
    wave n x * wave (-p) x = wave (n-p) x := by
  unfold wave
  rw [← fourier_add,show -n + -(-p) = -(n-p) by omega]

private theorem coeff_shift (g : ℝ → ℂ) (n p : ℤ) :
    coeff (fun x => wave (-p) x * g x) n = coeff g (n-p) := by
  simp only [coeff_integral,← mul_assoc,wave_shift]

private theorem coeff_const (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    coeff (fun x => c*f x) n = c*coeff f n :=
  fourierCoeffOn.const_mul f c n _

theorem coeff₂_const (c : ℂ) (f : ℝ → ℝ → ℂ) (n m : ℤ) :
    coeff₂ (fun x y => c*f x y) n m = c*coeff₂ f n m := by
  simp only [coeff₂,coeff_const]

theorem coeff₂_modulate (g : ℝ → ℝ → ℂ) (n m p q : ℤ) :
    coeff₂ (fun x y => character p q x y*g x y) n m = coeff₂ g (n-p) (m-q) := by
  simp only [coeff₂,character,mul_assoc,coeff_const,coeff_shift]

private theorem sliced_cont {f : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry) (m : ℤ) :
    Continuous (fun x => coeff (f x) m) := by
  simp only [coeff_integral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((wave_cont m).comp continuous_snd).mul hf

private theorem coeff_hasSum {ι : Type*} [Countable ι] (h : ι → ℝ → ℂ)
    (u : ℝ → ℂ) (w : ι → ℝ) (hw : Summable w) (hc : ∀ i, Continuous (h i))
    (bound : ∀ i x, x ∈ Icc (0:ℝ) 1 → ‖h i x‖ ≤ w i)
    (sum : ∀ x ∈ Icc (0:ℝ) 1, HasSum (fun i => h i x) (u x)) (n : ℤ) :
    HasSum (fun i => coeff (h i) n) (coeff u n) := by
  simp only [coeff_integral]
  have subset : Set.uIoc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => w i)
  · intro i; exact ((wave_cont n).mul (hc i)).aestronglyMeasurable
  · intro i; apply Filter.Eventually.of_forall; intro t ht
    rw [norm_mul,show ‖wave n t‖=1 from Circle.norm_coe _,one_mul]
    exact bound i t (subset ht)
  · exact Filter.Eventually.of_forall fun _ _ => hw
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht => (sum t (subset ht)).mul_left (wave n t)

/-- The double integral may be taken term by term. Its inputs are an ordinary
majorant summable over a countable index and convergence on the unit square. -/
theorem coeff₂_hasSum {ι : Type*} [Countable ι] (h : ι → ℝ → ℝ → ℂ)
    (u : ℝ → ℝ → ℂ) (w : ι → ℝ) (hw : Summable w) (hc : ∀ i, Continuous (h i).uncurry)
    (bound : ∀ i x, x ∈ Icc (0:ℝ) 1 → ∀ y ∈ Icc (0:ℝ) 1, ‖h i x y‖ ≤ w i)
    (sum : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, HasSum (fun i => h i x y) (u x y))
    (n m : ℤ) : HasSum (fun i => coeff₂ (h i) n m) (coeff₂ u n m) := by
  apply coeff_hasSum (fun i x => coeff (h i x) m) _ w hw (fun i => sliced_cont (hc i) m)
  · intro i x hx; exact coeff_bound (bound i x hx) m
  · intro x hx
    exact coeff_hasSum (fun i => h i x) _ w hw (fun i => (hc i).comp (continuous_const.prodMk continuous_id))
      (fun i => bound i x hx) (sum x hx) m

/-- The actual Fourier coefficient of the product on the left is given by
convolution with the absolutely summable character expansion of its first factor. -/
theorem product_convolution (a : ℤ × ℤ → ℂ) (f g : ℝ → ℝ → ℂ) {B : ℝ}
    (ha : Summable (fun k => ‖a k‖)) (hg : Continuous g.uncurry)
    (bg : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖g x y‖ ≤ B)
    (repr : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasSum (fun k => a k * character k.1 k.2 x y) (f x y))
    (n m : ℤ) : HasSum (fun k => a k * coeff₂ g (n-k.1) (m-k.2))
      (coeff₂ (fun x y => f x y * g x y) n m) := by
  let h := fun (k : ℤ × ℤ) x y => a k*(character k.1 k.2 x y*g x y)
  have hc (k : ℤ × ℤ) : Continuous (h k).uncurry :=
    continuous_const.mul ((((wave_cont _).comp continuous_fst).mul
      ((wave_cont _).comp continuous_snd)).mul hg)
  have hh := coeff₂_hasSum h (fun x y => f x y * g x y) (fun k => ‖a k‖*B) (ha.mul_right B) hc
    (fun k x hx y hy => by
      simp only [h,norm_mul,character_unit,one_mul]
      exact mul_le_mul_of_nonneg_left (bg x hx y hy) (norm_nonneg _))
    (fun x hx y hy => by simpa only [h,mul_assoc] using (repr x hx y hy).mul_right (g x y)) n m
  simpa only [h,coeff₂_const,coeff₂_modulate] using hh

#print axioms coeff₂_modulate
#print axioms coeff₂_hasSum
#print axioms product_convolution
end
end Schlafli.TorusOperation
