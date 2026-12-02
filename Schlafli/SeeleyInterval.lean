import Schlafli.SeeleySobolev
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Schlafli.SeeleyInterval
open SeeleyExtension Set
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def front (x : ℝ) := Real.smoothTransition (2-3*x)
def left (x : ℝ) := Real.smoothTransition (x+1)*front x
def right (x : ℝ) := Real.smoothTransition (x+1)*(1-front (1-x))

def interval (f : ℝ → E) (x : ℝ) := extend (fun y => left y • f y) x +
  extend (fun y => right y • f (1-y)) (1-x)

private theorem frontSmooth : ContDiff ℝ ∞ front :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
theorem leftSmooth : ContDiff ℝ ∞ left :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul frontSmooth
theorem rightSmooth : ContDiff ℝ ∞ right :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_const.sub (frontSmooth.comp (contDiff_const.sub contDiff_id)))

theorem cutAway (x : ℝ) (hx : x ≤ -1 ∨ 1 ≤ x) : left x = 0 ∧ right x = 0 := by
  rcases hx with h|h
  · have a := Real.smoothTransition.zero_of_nonpos (show x+1 ≤ 0 by linarith)
    simp [left,right,a]
  · have a := Real.smoothTransition.zero_of_nonpos (show 2-3*x ≤ 0 by linarith)
    have b := Real.smoothTransition.one_of_one_le (show 1 ≤ 2-3*(1-x) by linarith)
    simp [left,right,front,a,b]

theorem eqOn_interval (f : ℝ → E) (x : ℝ) (hx : x ∈ Icc 0 1) : interval f x = f x := by
  have z := hx.1
  have o := hx.2
  have a := Real.smoothTransition.one_of_one_le (show 1 ≤ x+1 by linarith)
  have b := Real.smoothTransition.one_of_one_le (show 1 ≤ (1-x)+1 by linarith)
  simp only [interval,extend,if_pos z,if_pos (sub_nonneg.mpr o),left,right,a,b,one_mul,
    sub_sub_cancel, ← add_smul,add_sub_cancel,one_smul]

theorem extend_congr_pos {f g : ℝ → E} (h : ∀ y, 0 ≤ y → f y=g y) : extend f = extend g := by
  funext x
  unfold extend
  split
  next hx => exact h x hx
  next hx =>
    unfold reflected; congr 1; funext n
    unfold row
    apply Finset.sum_congr rfl; intro j _
    rw [h _ (mul_nonneg_of_nonpos_of_nonpos (by linarith [freq_one n j]) (le_of_not_ge hx))]

/-- Dependence only on the actual given closed interval, even when two
ambient representatives disagree arbitrarily close to its complement. -/
theorem dependsOnly {f g : ℝ → E} (h : EqOn f g (Icc 0 1)) : interval f = interval g := by
  have a : extend (fun y => left y • f y) = extend (fun y => left y • g y) := by
    apply extend_congr_pos
    intro y hy
    by_cases h₁ : y ≤ 1
    · rw [h ⟨hy,h₁⟩]
    · rw [(cutAway y (Or.inr (le_of_not_ge h₁))).1,zero_smul,zero_smul]
  have b : extend (fun y => right y • f (1-y)) = extend (fun y => right y • g (1-y)) := by
    apply extend_congr_pos
    intro y hy
    by_cases h₁ : y ≤ 1
    · rw [h (show 1-y ∈ Icc 0 1 from ⟨by linarith, by linarith⟩)]
    · rw [(cutAway y (Or.inr (le_of_not_ge h₁))).2,zero_smul,zero_smul]
  funext x; simp only [interval,a,b]

private theorem extendAway (f : ℝ → E) (f0 : ∀ x, 1 ≤ x → f x=0) (x : ℝ)
    (hx : x ≤ -1 ∨ 1 ≤ x) : extend f x=0 := by
  rcases hx with h|h
  · rw [extend,if_neg (by linarith : ¬ 0 ≤ x),reflected]
    rw [← tsum_zero (β:=ℕ) (α:=E)]
    apply tsum_congr; intro n
    apply Finset.sum_eq_zero; intro j _
    rw [f0 _ (by simpa only [mul_neg,neg_mul] using one_le_mul_of_one_le_of_one_le (freq_one n j) (show 1 ≤ -x by linarith)),smul_zero]
  · rw [extend,if_pos (by linarith : 0 ≤ x),f0 _ h]

theorem vanishes (f : ℝ → E) {x : ℝ} (hx : x ≤ -1 ∨ 2 ≤ x) : interval f x=0 := by
  have zz (y : ℝ) (hy : 1 ≤ y) : (left y • f y)=0 ∧ (right y • f (1-y))=0 := by
    simp [(cutAway y (Or.inr hy)).1,(cutAway y (Or.inr hy)).2]
  unfold interval
  rw [extendAway _ (fun y hy => (zz y hy).1) x (by rcases hx with h|h; exact Or.inl h; exact Or.inr (by linarith)),
    extendAway _ (fun y hy => (zz y hy).2) (1-x) (by rcases hx with h|h; exact Or.inr (by linarith); exact Or.inl (by linarith)),add_zero]

private theorem compactHalf (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (extend f) := by
  have bd (k : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedDeriv k f x‖ ≤ C := by
    let K := tsupport (iteratedFDeriv ℝ k f)
    have hb := (hc.iteratedFDeriv (𝕜:=ℝ) k).exists_bound_of_continuousOn
      ((hf.continuous_iteratedFDeriv (show (k:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞):WithTop ℕ∞) by exact_mod_cast (le_of_lt (ENat.coe_lt_top k)))).continuousOn)
    obtain ⟨A,u⟩ := hb
    refine ⟨max 0 A,fun x => ?_⟩
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases hx : x ∈ K
    · exact (u x hx).trans (le_max_right _ _)
    · have z : iteratedFDeriv ℝ k f x = 0 := by
        by_contra hn; exact hx (subset_closure hn)
      rw [z,norm_zero]; exact le_max_left _ _
  choose A bounds using bd
  have derivs (k : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (show (k:WithTop ℕ∞) < (↑(⊤:ℕ∞):WithTop ℕ∞) by exact_mod_cast (ENat.coe_lt_top k)) x).hasDerivAt
  simpa using (smooth_extension (fun k => iteratedDeriv k f) derivs A bounds).1

/-- One fixed interval-to-line operator gives a compactly supported smooth
extension of every smooth ambient representative. -/
theorem intervalSmooth (f : ℝ → E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (interval f) := by
  have core {g : ℝ → E} (h : ∀ x, x ≤ -1 ∨ 1 ≤ x → g x=0) : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
    intro x hx; by_contra hn
    simp only [Set.mem_Icc,not_and_or,not_le] at hn
    exact hx (h x (hn.imp (fun hh => le_of_lt hh) (fun hh => le_of_lt hh)))
  have a := compactHalf (fun y => left y • f y) (leftSmooth.smul hf)
    (core (fun x hx => by rw [(cutAway x hx).1,zero_smul]))
  have b := compactHalf (fun y => right y • f (1-y))
    (rightSmooth.smul (hf.comp (contDiff_const.sub contDiff_id)))
    (core (fun x hx => by rw [(cutAway x hx).2,zero_smul]))
  exact a.add (b.comp (contDiff_const.sub contDiff_id))

#print axioms dependsOnly
#print axioms intervalSmooth
end
end Schlafli.SeeleyInterval



