import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! Growth under composition at a variable smoothing frequency. A guard of d
bounds the first d derivatives independently of the frequency. The full
partition formula preserves this guard, including d = 0 for the outer map. -/
namespace Conformal49.GuardedComposition
open Set
open scoped ContDiff BigOperators
noncomputable section

private theorem sum_cut {ι : Type} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    ∑ i ∈ s, (f i-d) ≤ (∑ i ∈ s, f i)-d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    omega

theorem partition_order {n : ℕ} (c : OrderedFinpartition n) (d : ℕ) :
    (c.length-d) + (∑ i, (c.partSize i-max 1 d)) ≤ n-d := by
  have total : ∑ i, c.partSize i = n := by simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
  by_cases len : d ≤ c.length
  · have localBound (i : Fin c.length) : c.partSize i-max 1 d + 1 ≤ c.partSize i := by
      have := c.partSize_pos i
      omega
    have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
    rw [Finset.sum_add_distrib,total] at s
    have budget : (∑ i, (c.partSize i-max 1 d)) + c.length ≤ n := by simpa using s
    have ln := c.length_le
    omega
  · have s := sum_cut Finset.univ c.partSize (max 1 d)
    rw [total] at s
    omega

def constant (A B : ℕ → ℝ) (n : ℕ) :=
  ∑ c : OrderedFinpartition n, A c.length * ∏ i, B (c.partSize i)

theorem constant_nonneg {A B : ℕ → ℝ} (an : ∀ i, 0 ≤ A i) (bn : ∀ i, 0 ≤ B i) (n : ℕ) :
    0 ≤ constant A B n :=
  Finset.sum_nonneg (fun c _ => mul_nonneg (an c.length) (Finset.prod_nonneg (fun i _ => bn (c.partSize i))))

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem at_point {f : Y → Z} {g : X → Y} {x : X}
    (sf : ContDiffAt ℝ ∞ f (g x)) (sg : ContDiffAt ℝ ∞ g x) (n d : ℕ)
    {P : ℝ} (p1 : 1 ≤ P) {A B : ℕ → ℝ} (an : ∀ j, 0 ≤ A j) (bn : ∀ j, 0 ≤ B j)
    (outer : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f (g x)‖ ≤ A k * P^(k-d))
    (inner : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g x‖ ≤ B k * P^(k-max 1 d)) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ constant A B n * P^(n-d) := by
  have pn : 0 ≤ P := zero_le_one.trans p1
  rw [iteratedFDeriv_comp sf sg (WithTop.coe_le_coe.mpr le_top),FormalMultilinearSeries.taylorComp,
    constant,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length f (g x)‖ * (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) g x‖) ≤ _
  have bnd := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => norm_nonneg (iteratedFDeriv ℝ (c.partSize i) g x))
    (fun i _ => inner _ (c.partSize_le i))
  apply (mul_le_mul (outer _ c.length_le) bnd (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg (an _) (pow_nonneg pn _))).trans
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  calc
    _ = (A c.length * ∏ i, B (c.partSize i)) *
          P^((c.length-d) + ∑ i, (c.partSize i-max 1 d)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 (partition_order c d))
      (mul_nonneg (an _) (Finset.prod_nonneg (fun i _ => bn _)))

/-- A fixed outer function costs no powers of the smoothing frequency. In
particular its argument may have guard zero. -/
theorem at_fixed_outer {f : Y → Z} {g : X → Y} {x : X}
    (sf : ContDiffAt ℝ ∞ f (g x)) (sg : ContDiffAt ℝ ∞ g x) (n d : ℕ)
    {P : ℝ} (p1 : 1 ≤ P) {A B : ℕ → ℝ} (an : ∀ j, 0 ≤ A j) (bn : ∀ j, 0 ≤ B j)
    (outer : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f (g x)‖ ≤ A k)
    (inner : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g x‖ ≤ B k * P^(k-d)) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ constant A B n * P^(n-d) := by
  have pn : 0 ≤ P := zero_le_one.trans p1
  rw [iteratedFDeriv_comp sf sg (WithTop.coe_le_coe.mpr le_top),FormalMultilinearSeries.taylorComp,
    constant,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length f (g x)‖ * (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) g x‖) ≤ _
  have bnd := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => norm_nonneg (iteratedFDeriv ℝ (c.partSize i) g x))
    (fun i _ => inner _ (c.partSize_le i))
  apply (mul_le_mul (outer _ c.length_le) bnd (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (an _)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←mul_assoc]
  have parts : ∑ i, c.partSize i = n := by simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
  have order := sum_cut Finset.univ c.partSize d
  rw [parts] at order
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 order)
    (mul_nonneg (an _) (Finset.prod_nonneg (fun i _ => bn _)))

end
end Conformal49.GuardedComposition
