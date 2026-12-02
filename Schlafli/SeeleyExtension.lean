import Schlafli.SeeleyMoments
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Schlafli.SeeleyExtension
open SeeleyMoments Filter Set
open scoped Topology BigOperators ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def freq (n j : ℕ) : ℝ := scale n (residual n) j
def weight (n j k : ℕ) := coeff n (residual n) j * (-freq n j)^k
def J (n : ℕ) := (poly n).support
def B (k n : ℕ) := rowAbs n (residual n) k

theorem freq_one (n j : ℕ) : 1 ≤ freq n j := scale_one _ _ _
theorem weightSum (k n : ℕ) :
    ∑ j ∈ J n, weight n j k = (-1:ℝ)^k * moment n (residual n) k := by
  unfold moment J weight freq
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  rw [neg_eq_neg_one_mul, mul_pow]; ring

theorem absWeight (k n : ℕ) : ∑ j ∈ J n, |weight n j k| = B k n := by
  unfold J weight B rowAbs freq
  apply Finset.sum_congr rfl; intro j _
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (zero_le_one.trans (scale_one _ _ _))]

theorem allMoments (k : ℕ) : HasSum (fun n => ∑ j ∈ J n, weight n j k) 1 := by
  have fin : Summable (fun n => moment n (residual n) k) :=
    summable_of_ne_finset_zero (s:=Finset.range (k+1)) fun n hn => lower_moment _ _ (by simpa using hn)
  have h := fin.hasSum.mul_left ((-1:ℝ)^k)
  rw [sum_moments,← mul_pow,neg_mul_neg,one_mul,one_pow] at h
  simpa only [weightSum] using h

/-- A bounded smooth representative is only needed to justify differentiation
under the sum. The negative-side formula reads inputs strictly on the
positive half-line. -/
def row (f : ℝ → E) (k n : ℕ) (x : ℝ) : E :=
  ∑ j ∈ J n, (weight n j k) • f (-freq n j*x)
def reflected (f : ℝ → E) (k : ℕ) (x : ℝ) : E := ∑' n, row f k n x
def extend (f : ℝ → E) (x : ℝ) : E :=
  if 0 ≤ x then f x else reflected f 0 x

theorem row_norm (f : ℝ → E) (k n : ℕ) (x : ℝ) {A : ℝ}
    (h : ∀ j ∈ J n, ‖f (-freq n j*x)‖ ≤ A) : ‖row f k n x‖ ≤ B k n * A := by
  unfold row
  rw [← absWeight,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _))

theorem seam (f : ℝ → E) (k : ℕ) : reflected f k 0 = f 0 := by
  have h := (allMoments k).smul_const (f 0)
  simpa only [reflected,row,mul_zero,Finset.sum_smul,one_smul] using h.tsum_eq

theorem row_derivative {f g : ℝ → E} (h : ∀ x, HasDerivAt f (g x) x) (k n : ℕ) (x : ℝ) :
    HasDerivAt (row f k n) (row g (k+1) n x) x := by
  apply HasDerivAt.sum
  intro j _
  let c := -freq n j
  have d : HasDerivAt (fun z : ℝ => c*z) c x := by simpa using (hasDerivAt_id x).const_mul c
  have chain := ((h (c*x)).scomp x d).const_smul (weight n j k)
  simpa only [Function.comp_def,weight,pow_succ,smul_smul,mul_assoc,c] using chain

theorem reflected_derivative {f g : ℝ → E} (h : ∀ x, HasDerivAt f (g x) x)
    {A A' : ℝ} (hf : ∀ x, ‖f x‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ A') (k : ℕ) (x : ℝ) :
    HasDerivAt (reflected f k) (reflected g (k+1) x) x := by
  apply hasDerivAt_tsum (y₀:=(0:ℝ)) ((absolute_moments (k+1)).mul_right A')
    (row_derivative h k) (fun n y => row_norm g (k+1) n y (fun _ _ => hg _)) _ x
  exact ((absolute_moments k).mul_right A).of_norm_bounded _ (fun n =>
    row_norm f k n 0 (fun _ _ => hf _))

def glued (f : ℝ → E) (k : ℕ) (x : ℝ) :=
  if 0 ≤ x then f x else reflected f k x

theorem glued_neg (f : ℝ → E) (k : ℕ) (x : ℝ) (hx : x ≤ 0) : glued f k x = reflected f k x := by
  rcases lt_or_eq_of_le hx with h|rfl
  · exact if_neg (not_le.mpr h)
  · simp [glued,seam]

theorem glued_derivative {f g : ℝ → E} (h : ∀ x, HasDerivAt f (g x) x)
    {A A' : ℝ} (hf : ∀ x, ‖f x‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ A') (k : ℕ) (x : ℝ) :
    HasDerivAt (glued f k) (glued g (k+1) x) x := by
  have left := reflected_derivative h hf hg k
  rcases lt_trichotomy x 0 with neg|rfl|pos
  · rw [glued_neg g _ _ neg.le]
    apply (left x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds neg] with y hy
    exact glued_neg f k y hy.le
  · simp only [glued,le_refl,if_true]
    have hpos : HasDerivWithinAt (glued f k) (g 0) (Ici 0) 0 :=
      (h 0).hasDerivWithinAt.congr_of_mem (fun y hy => if_pos hy) (by simp)
    have hneg : HasDerivWithinAt (glued f k) (g 0) (Iic 0) 0 := by
      rw [← seam g (k+1)]
      exact (left 0).hasDerivWithinAt.congr_of_mem (fun y hy => glued_neg f k y hy) (by simp)
    have q := hpos.union hneg
    rw [union_comm,Iic_union_Ici,hasDerivWithinAt_univ] at q
    exact q
  · rw [show glued g (k+1) x=g x from if_pos pos.le]
    apply (h x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds pos] with y hy
    exact if_pos hy.le

/-- One extension simultaneously matches every one-sided derivative order.
The underlying formula for its values has no regularity-order parameter. -/
theorem smooth_extension (f : ℕ → ℝ → E) (df : ∀ k x, HasDerivAt (f k) (f (k+1) x) x)
    (A : ℕ → ℝ) (bound : ∀ k x, ‖f k x‖ ≤ A k) :
    ContDiff ℝ ∞ (extend (f 0)) ∧
    ∀ k, iteratedDeriv k (extend (f 0)) = glued (f k) k := by
  let ext := fun k => glued (f k) k
  have h (k : ℕ) (x : ℝ) : HasDerivAt (ext k) (ext (k+1) x) x :=
    glued_derivative (df k) (bound k) (bound (k+1)) k x
  have der (k : ℕ) : deriv (ext k) = ext (k+1) := funext fun x => (h k x).deriv
  have sm (n : ℕ) : ∀ k, ContDiff ℝ n (ext k) := by
    induction n with
    | zero => intro k; exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (h k x).continuousAt)
    | succ n ih =>
      intro k
      simp only [Nat.cast_succ] 
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun x => (h k x).differentiableAt,?_,?_⟩
      · simp
      · rw [der]; exact ih _
  refine ⟨contDiff_infty.mpr fun n => sm n 0,?_⟩
  intro k; induction k with
  | zero => simp only [iteratedDeriv_zero]; rfl
  | succ k ih => rw [iteratedDeriv_succ,ih]; exact der k

#print axioms smooth_extension
end
end Schlafli.SeeleyExtension

