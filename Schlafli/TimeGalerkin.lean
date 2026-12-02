import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

namespace Schlafli.TimeGalerkin
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def Sol (v : ℝ → E → E) (a b : ℝ) (x : E) : Prop :=
  ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (v t (u t)) (Icc a b) t

omit [CompleteSpace E] in
private theorem glue {v : ℝ → E → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {x : E} (l : Sol v a b x) (r : ∀ z, Sol v b c z) : Sol v a c x := by
  obtain ⟨u,ua,du⟩ := l
  obtain ⟨w,wb,dw⟩ := r (u b)
  let f := fun t : ℝ => if t ≤ b then u t else w t
  have left (t : ℝ) (ht : t ∈ Icc a b) : f t = u t := if_pos ht.2
  have right (t : ℝ) (ht : t ∈ Icc b c) : f t = w t := by
    by_cases h : t ≤ b
    · obtain rfl := le_antisymm h ht.1
      simpa [f] using wb.symm
    · exact if_neg h
  refine ⟨f,(left _ ⟨le_rfl,hab⟩).trans ua, fun t ht => ?_⟩
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  apply HasDerivWithinAt.union
  · by_cases h : t ∈ Icc a b
    · rw [left t h]; exact (du t h).congr_of_mem left h
    · exact HasFDerivWithinAt.of_not_mem_closure (by simpa [isClosed_Icc.closure_eq] using h)
  · by_cases h : t ∈ Icc b c
    · rw [right t h]; exact (dw t h).congr_of_mem right h
    · exact HasFDerivWithinAt.of_not_mem_closure (by simpa [isClosed_Icc.closure_eq] using h)

/-- Arbitrary Banach-valued affine equation with continuous coefficients on the
entire prescribed interval. No bound on its length or smallness of A is required. -/
theorem exists_on_interval {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E) (f : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hf : ContinuousOn f (Icc a b)) (x₀ : E) :
    ∃ u : ℝ → E, u a = x₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)+f t) (Icc a b) t) ∧
      ContinuousOn (fun t => A t (u t)+f t) (Icc a b) := by
  obtain ⟨K₁,h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨K₂,h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let K := max 1 (max K₁ K₂)
  have kp : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have ka (t : ℝ) (h : t ∈ Icc a b) : ‖A t‖ ≤ K :=
    (h₁ t h).trans ((le_max_left _ _).trans (le_max_right _ _))
  have kf (t : ℝ) (h : t ∈ Icc a b) : ‖f t‖ ≤ K :=
    (h₂ t h).trans ((le_max_right _ _).trans (le_max_right _ _))
  let v := fun t (x : E) => A t x + f t
  have alg (n : ℕ) : ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
      2*K*(r-l) ≤ 2^n → ∀ x, Sol v l r x := by
    induction n with
    | zero =>
      intro l r hl hlr hr hlen x
      let R := ‖x‖+1
      have Rpos : 0 ≤ R := by dsimp [R]; positivity
      have subI : Icc l r ⊆ Icc a b := Icc_subset_Icc hl hr
      apply IsPicardLindelof.exists_forall_hasDerivWithinAt_Icc_eq x
        (L := ⟨K,kp⟩) (C:=2*K*R) (R:=R)
      refine ⟨⟨le_rfl,hlr⟩,Rpos,?_,?_,?_,?_⟩
      · intro t ht
        apply LipschitzWith.lipschitzOnWith
        apply LipschitzWith.of_dist_le_mul
        intro y z
        simp only [v, dist_eq_norm,add_sub_add_right_eq_sub,← map_sub]
        exact ((A t).le_opNorm (y-z)).trans
          (mul_le_mul_of_nonneg_right (ka _ (subI ht)) (norm_nonneg _))
      · intro y _
        exact ((hA.clm_apply continuousOn_const).add hf).mono subI
      · intro t ht y hy
        have hdist : ‖y-x‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hy
        have hnorm : ‖y‖ ≤ R+‖x‖ := by
          calc
            _ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hdist _)
        apply (norm_add_le _ _).trans
        calc
          _ ≤ K*(R+‖x‖) + K := add_le_add
            (((A t).le_opNorm y).trans (mul_le_mul (ka _ (subI ht)) hnorm (norm_nonneg _) kp))
            (kf _ (subI ht))
          _ = _ := by dsimp [R]; ring
      · rw [sub_self,max_eq_left (sub_nonneg.mpr hlr)]
        calc
          _ = (2*K*(r-l))*R := by ring
          _ ≤ 1*R := mul_le_mul_of_nonneg_right (by simpa using hlen) Rpos
          _ = _ := one_mul _
    | succ n ih =>
      intro l r hl hlr hr hlen x
      rw [pow_succ] at hlen
      let m := (l+r)/2
      have lm : l ≤ m := by dsimp [m]; linarith
      have mr : m ≤ r := by dsimp [m]; linarith
      apply glue lm mr (ih l m hl lm (mr.trans hr) (by dsimp [m]; nlinarith) x)
      exact ih m r (hl.trans lm) mr hr (by dsimp [m]; nlinarith)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*K*(b-a)) (by norm_num : (1:ℝ)<2)
  obtain ⟨u,hu,du⟩ := alg n a b le_rfl hab le_rfl hn.le x₀
  exact ⟨u,hu,du,(hA.clm_apply (fun t ht => (du t ht).continuousWithinAt)).add hf⟩

variable {ι : Type*} [Fintype ι]

/-- For a finite Fourier window, a time-dependent matrix kernel permits arbitrary
mode coupling. Each entry may be a real-linear map on the block of amplitudes. -/
def modeOperator (A : ι → ι → E →L[ℝ] E) : (ι → E) →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi fun i => ∑ j, (A i j).comp (ContinuousLinearMap.proj j)

theorem coupled_modes [FiniteDimensional ℝ E] {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → ι → ι → E →L[ℝ] E) (f : ℝ → ι → E)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (x₀ : ι → E) :
    ∃ u : ℝ → ι → E, u a = x₀ ∧ (∀ t ∈ Icc a b,
      HasDerivWithinAt u (fun i => (∑ j, A t i j (u t j))+f t i) (Icc a b) t) ∧
      ContinuousOn (fun t i => (∑ j, A t i j (u t j))+f t i) (Icc a b) := by
  have eval (t : ℝ) (y : ι → E) (i : ι) : modeOperator (A t) y i = ∑ j, A t i j (y j) := by
    simp [modeOperator,ContinuousLinearMap.sum_apply]
  have hB : ContinuousOn (fun t => modeOperator (A t)) (Icc a b) := by
    apply continuousOn_clm_apply.mpr
    intro y
    apply continuousOn_pi.mpr
    intro i
    simp only [eval]
    exact continuousOn_finset_sum _ fun j _ => (hA i j).clm_apply continuousOn_const
  obtain ⟨u,hu,du,cu⟩ := exists_on_interval hab (fun t => modeOperator (A t)) f hB hf x₀
  have eq (t : ℝ) : modeOperator (A t) (u t)+f t = fun i => (∑ j, A t i j (u t j))+f t i := by
    funext i; simp only [Pi.add_apply,eval]
  exact ⟨u,hu, fun t ht => (eq t) ▸ du t ht, by simpa only [eq] using cu⟩

theorem smooth_coupled_modes [FiniteDimensional ℝ E] {a b : ℝ} (hab : a < b)
    (A : ℝ → ι → ι → E →L[ℝ] E) (f : ℝ → ι → E)
    (hA : ∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => A t i j) (Icc a b))
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Icc a b)) (x₀ : ι → E) :
    ∃ u : ℝ → ι → E, u a = x₀ ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (Icc a b) ∧
      ∀ t ∈ Icc a b,
        HasDerivWithinAt u (fun i => (∑ j, A t i j (u t j))+f t i) (Icc a b) t := by
  obtain ⟨u,hu,du,_⟩ := coupled_modes hab.le A f (fun i j => (hA i j).continuousOn)
    hf.continuousOn x₀
  refine ⟨u,hu,contDiffOn_infty.mpr ?_,du⟩
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (fun t ht => (du t ht).continuousWithinAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht => (du t ht).differentiableWithinAt, (by simp), ?_⟩
    have hrhs : ContDiffOn ℝ n (fun t i => (∑ j, A t i j (u t j))+f t i) (Icc a b) := by
      apply contDiffOn_pi.mpr; intro i
      refine (ContDiffOn.sum fun j _ => ((contDiffOn_infty.mp (hA i j)) n).clm_apply
        ((contDiffOn_pi.mp ih) j)).add ((contDiffOn_pi.mp ((contDiffOn_infty.mp hf) n)) i)
    exact hrhs.congr (fun t ht => (du t ht).derivWithin ((uniqueDiffOn_Icc hab) t ht))

#print axioms smooth_coupled_modes
#print axioms exists_on_interval
#print axioms coupled_modes
end
end Schlafli.TimeGalerkin
