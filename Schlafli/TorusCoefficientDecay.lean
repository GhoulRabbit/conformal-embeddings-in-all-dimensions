import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Schlafli.TorusCoefficientDecay
open Set Complex MeasureTheory
open scoped Real Interval
noncomputable section

def coeff (f : ℝ → ℂ) (k : ℤ) := fourierCoeffOn (by norm_num : (0:ℝ)<1) f k
def wave (k : ℤ) (x : ℝ) := fourier (-k) (x : AddCircle (1:ℝ))

theorem coeff_integral (f : ℝ → ℂ) (k : ℤ) :
    coeff f k = ∫ x in (0:ℝ)..1, wave k x * f x := by
  simp [coeff,fourierCoeffOn_eq_integral,wave,smul_eq_mul]

private theorem wave_unit (k : ℤ) (x : ℝ) : ‖wave k x‖=1 := Circle.norm_coe _
private theorem wave_cont (k : ℤ) : Continuous (wave k) :=
  (map_continuous (fourier (-k))).comp (AddCircle.continuous_mk' _)

theorem coeff_bound {f : ℝ → ℂ} {B : ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ B) (k : ℤ) :
    ‖coeff f k‖ ≤ B := by
  rw [coeff_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => wave k x*f x) (a := (0:ℝ)) (b:=1) (C:=B) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      rw [norm_mul,wave_unit,one_mul]
      exact hf x ⟨hx.1.le,hx.2⟩)
  simpa using h

def omega (k : ℤ) : ℂ := 2*(Real.pi:ℂ)*I*k

private theorem ibp {f g : ℝ → ℂ} {k : ℤ} (hk : k ≠ 0)
    (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g) (bound : f 1=f 0) :
    omega k * coeff f k = coeff g k := by
  have h := fourierCoeffOn_of_hasDerivAt (by norm_num : (0:ℝ)<1) hk
    (fun t _ => df t) (cg.intervalIntegrable 0 1)
  change omega k * fourierCoeffOn _ f k = fourierCoeffOn _ g k
  rw [h,bound,sub_self,mul_zero,zero_sub]
  unfold omega
  push_cast
  field_simp [hk,Real.pi_ne_zero]

/-- A derivative jet on the coordinate slice. Only the endpoints of its
first four entries are identified; a full periodic extension is not required. -/
structure Slice (f : ℝ → ℂ) (B : ℝ) where
  jet : ℕ → ℝ → ℂ
  init : jet 0 = f
  continuous : ∀ j ≤ 4, Continuous (jet j)
  deriv : ∀ j < 4, ∀ x, HasDerivAt (jet j) (jet (j+1) x) x
  endpoints : ∀ j < 4, jet j 1 = jet j 0
  baseBound : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ B
  lastBound : ∀ x ∈ Icc (0:ℝ) 1, ‖jet 4 x‖ ≤ B

def periodic_slice {f : ℝ → ℂ} {B : ℝ} (h : ContDiff ℝ 4 f) (p : Function.Periodic f 1)
    (lo : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ B)
    (hi : ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDeriv 4 f x‖ ≤ B) : Slice f B where
  jet n := iteratedDeriv n f
  init := iteratedDeriv_zero
  continuous j hj := h.continuous_iteratedDeriv j (by exact_mod_cast hj)
  deriv j hj x := by
    rw [iteratedDeriv_succ]
    exact (h.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
  endpoints j _ := by
    have e := iteratedDeriv_comp_add_const j f 1
    rw [show (fun x => f (x+1)) = f from funext p] at e
    simpa using (congrFun e (0:ℝ)).symm
  baseBound := lo
  lastBound := hi

theorem slice_decay {f : ℝ → ℂ} {B : ℝ} (h : Slice f B) (k : ℤ) :
    ‖coeff f k‖ ≤ B/(1+|(k:ℝ)|)^4 := by
  by_cases hk : k=0
  · subst k; simpa using coeff_bound h.baseBound 0
  have step (j : ℕ) (hj : j<4) := ibp hk (h.deriv j hj)
    (h.continuous (j+1) (by omega)) (h.endpoints j hj)
  have iter (j : ℕ) (hj : j ≤ 4) : (omega k)^j * coeff f k = coeff (h.jet j) k := by
    induction j with
    | zero => simp [h.init]
    | succ j ih => rw [pow_succ',mul_assoc,ih (by omega),step j (by omega)]
  have H := congrArg norm (iter 4 le_rfl)
  rw [norm_mul,norm_pow] at H
  have wnorm : ‖omega k‖ = 2*Real.pi*|(k:ℝ)| := by
    simp [omega,norm_mul,Complex.norm_intCast,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [wnorm] at H
  have ki : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
  have lower : 1+|(k:ℝ)| ≤ 2*Real.pi*|(k:ℝ)| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (abs_nonneg (k:ℝ))]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lower 4)
    (norm_nonneg _)).trans (H.le.trans (coeff_bound h.lastBound k))

def coeff₂ (f : ℝ → ℝ → ℂ) (n m : ℤ) := coeff (fun x => coeff (f x) m) n

theorem coeff₂_swap {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (n m : ℤ) :
    coeff₂ f n m = coeff₂ (fun y x => f x y) m n := by
  let g := fun x y : ℝ => wave n x * (wave m y * f x y)
  have cg : Continuous (Function.uncurry g) :=
    ((wave_cont n).comp continuous_fst).mul (((wave_cont m).comp continuous_snd).mul hf)
  have gi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set (cg.continuousOn.integrableOn_compact
      (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc))
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have swap := integral_integral_swap gi
  rw [coeff₂,coeff₂, coeff_integral,coeff_integral]
  simp_rw [coeff_integral,← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  convert swap using 2
  all_goals first | rfl | (funext x; congr 1; funext y; dsimp [g]; ring)

theorem coeff₂_decay {f : ℝ → ℝ → ℂ} {B : ℝ}
    (hf : Continuous (Function.uncurry f))
    (h₁ : ∀ y ∈ Icc (0:ℝ) 1, Slice (fun x => f x y) B)
    (h₂ : ∀ x ∈ Icc (0:ℝ) 1, Slice (f x) B) (n m : ℤ) :
    ‖coeff₂ f n m‖ ≤ B/(1+max |(n:ℝ)| |(m:ℝ)|)^4 := by
  rcases le_total |(n:ℝ)| |(m:ℝ)| with hn|hm
  · rw [max_eq_right hn]
    exact coeff_bound (fun x hx => slice_decay (h₂ x hx) m) n
  · rw [max_eq_left hm,coeff₂_swap hf]
    exact coeff_bound (fun y hy => slice_decay (h₁ y hy) n) m

/-- A direct bound in terms of a true periodic C⁴ coefficient field on the
unit two-torus and its two pure fourth partial derivatives. -/
theorem periodic_field_decay {f : ℝ → ℝ → ℂ} {B : ℝ}
    (hf : ContDiff ℝ 4 (Function.uncurry f))
    (px : ∀ y, Function.Periodic (fun x => f x y) 1)
    (py : ∀ x, Function.Periodic (f x) 1)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖f x y‖ ≤ B)
    (hx : ∀ y ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDeriv 4 (fun z => f z y) x‖ ≤ B)
    (hy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖iteratedDeriv 4 (f x) y‖ ≤ B)
    (n m : ℤ) : ‖coeff₂ f n m‖ ≤ B/(1+max |(n:ℝ)| |(m:ℝ)|)^4 :=
  coeff₂_decay hf.continuous
    (fun y h => periodic_slice (hf.comp (contDiff_id.prodMk contDiff_const)) (px y)
      (fun x ix => h0 x ix y h) (hx y h))
    (fun x h => periodic_slice (hf.comp (contDiff_const.prodMk contDiff_id)) (py x)
      (h0 x h) (hy x h)) n m

#print axioms periodic_field_decay
#print axioms slice_decay
#print axioms periodic_slice
#print axioms coeff₂_swap
#print axioms coeff₂_decay
end
end Schlafli.TorusCoefficientDecay
