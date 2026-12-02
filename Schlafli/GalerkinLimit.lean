import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Schlafli.GalerkinLimit
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A uniformly bounded cutoff that is eventually the identity on each
member of a dense class (for instance the trigonometric polynomials)
approximates every element strongly, including at the higher spatial order. -/
theorem cutoff_of_dense (J : ℕ → X →L[ℝ] X) {C : ℝ} (bound : ∀ n, ‖J n‖ ≤ C)
    (D : Set X) (dense : Dense D) (exactOn : ∀ p ∈ D, ∀ᶠ n in atTop, J n p=p)
    (x : X) : Tendsto (fun n => J n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := (norm_nonneg (J 0)).trans (bound 0)
  have hc' : 0 < C+1 := by linarith
  obtain ⟨p,hp,close⟩ := dense.exists_dist_lt x (div_pos hε hc')
  rw [dist_eq_norm,lt_div_iff₀ hc'] at close
  filter_upwards [exactOn p hp] with n hn
  rw [dist_eq_norm]
  calc
    ‖J n x-x‖ ≤ ‖J n x-p‖+‖p-x‖ := by simpa only [dist_eq_norm] using dist_triangle (J n x) p x
    _ = ‖J n (x-p)‖ + ‖x-p‖ := by rw [map_sub,hn,norm_sub_rev p x]
    _ ≤ C*‖x-p‖ + ‖x-p‖ := add_le_add
      (((J n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))) le_rfl
    _ < ε := by linarith

/-- Strongly converging, uniformly bounded truncations preserve limits even
when the input changes with the truncation level. -/
theorem moving_cutoff (J : ℕ → X →L[ℝ] X) {C : ℝ}
    (bound : ∀ n, ‖J n‖ ≤ C) (approx : ∀ x : X, Tendsto (fun n => J n x) atTop (𝓝 x))
    {v : ℕ → X} {x : X} (vlim : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => J n (v n)) atTop (𝓝 x) := by
  have e : Tendsto (fun n => J n (v n-x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ((J n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)))
    have h := tendsto_iff_norm_sub_tendsto_zero.mp vlim
    simpa using h.const_mul C
  simpa only [map_sub,sub_add_cancel,zero_add] using e.add (approx x)

/-- Closed-interval limit of a doubly truncated evolution. X can carry one
more spatial derivative than Y. No convergence of time derivatives is an
input. The Bochner integral identity includes both endpoints. -/
theorem solve_from_cutoffs {a b : ℝ} (hab : a ≤ b)
    (incl : X →L[ℝ] Y) (L : ℝ → X →L[ℝ] Y) (f : ℝ → Y)
    (J : ℕ → X →L[ℝ] X) (K : ℕ → Y →L[ℝ] Y)
    (uN : ℕ → ℝ → X) (u : ℝ → X) (initial : Y)
    {C D U : ℝ} (hJ : ∀ n, ‖J n‖ ≤ C) (hK : ∀ n, ‖K n‖ ≤ D)
    (jlim : ∀ x, Tendsto (fun n => J n x) atTop (𝓝 x))
    (klim : ∀ y, Tendsto (fun n => K n y) atTop (𝓝 y))
    (cL : ContinuousOn L (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (cuN : ∀ n, ContinuousOn (uN n) (Icc a b)) (cu : ContinuousOn u (Icc a b))
    (unBound : ∀ n t, t ∈ Icc a b → ‖uN n t‖ ≤ U)
    (unLim : ∀ t ∈ Icc a b, Tendsto (fun n => uN n t) atTop (𝓝 (u t)))
    (ia : ∀ n, incl (uN n a) = initial)
    (ode : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (fun s => incl (uN n s))
      (K n (L t (J n (uN n t))+f t)) (Icc a b) t) :
    incl (u a) = initial ∧ (∀ t ∈ Icc a b,
      incl (u t) = initial + ∫ s in a..t, L s (u s)+f s) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => incl (u s)) (L t (u t)+f t) (Icc a b) t := by
  let F (n : ℕ) (t : ℝ) := K n (L t (J n (uN n t))+f t)
  let G (t : ℝ) := L t (u t)+f t
  have cn (n : ℕ) : ContinuousOn (F n) (Icc a b) :=
    (K n).continuous.comp_continuousOn
      ((cL.clm_apply ((J n).continuous.comp_continuousOn (cuN n))).add cf)
  have cg : ContinuousOn G (Icc a b) := (cL.clm_apply cu).add cf
  have pt (t : ℝ) (ht : t ∈ Icc a b) : Tendsto (fun n => F n t) atTop (𝓝 (G t)) :=
    moving_cutoff K hK klim (((L t).continuous.tendsto _ |>.comp
      (moving_cutoff J hJ jlim (unLim t ht))).add tendsto_const_nhds)
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cL
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  have hD : 0 ≤ D := (norm_nonneg _).trans (hK 0)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hJ 0)
  have hA : 0 ≤ A := (norm_nonneg _).trans (ha a ⟨le_rfl,hab⟩)
  have bound (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ‖F n t‖ ≤ D*(A*(C*U)+B) := by
    have h₁ : ‖J n (uN n t)‖ ≤ C*U := ((J n).le_opNorm _).trans <|
      mul_le_mul (hJ n) (unBound n t ht) (norm_nonneg _) hC
    have h₂ : ‖L t (J n (uN n t))‖ ≤ A*(C*U) := ((L t).le_opNorm _).trans <|
      mul_le_mul (ha t ht) h₁ (norm_nonneg _) hA
    exact ((K n).le_opNorm _).trans (mul_le_mul (hK n)
      ((norm_add_le _ _).trans (add_le_add h₂ (hb t ht))) (norm_nonneg _) hD)
  have eqn (t : ℝ) (ht : t ∈ Icc a b) :
      incl (u t) = initial + ∫ s in a..t, G s := by
    have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have sub' : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans sub
    have ftc (n : ℕ) : (∫ s in a..t, F n s) = incl (uN n t)-initial := by
      rw [← ia n]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      · exact incl.continuous.comp_continuousOn ((cuN n).mono sub)
      · intro s hs
        apply (ode n s (sub (Ioo_subset_Icc_self hs))).hasDerivAt
        exact Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht.1]
        exact (cn n).mono sub
    have intLim : Tendsto (fun n => ∫ s in a..t, F n s) atTop (𝓝 (∫ s in a..t, G s)) := by
      simp only [intervalIntegral.integral_of_le ht.1]
      apply tendsto_integral_of_dominated_convergence (fun _ => D*(A*(C*U)+B))
      · intro n; exact ((cn n).mono sub').aestronglyMeasurable measurableSet_Ioc
      · exact integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
      · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using bound n s (sub' hs)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using pt s (sub' hs)
    have hl := (incl.continuous.tendsto _ |>.comp (unLim t ht)).sub (tendsto_const_nhds (x:=initial))
    simp_rw [ftc] at intLim
    have eq := tendsto_nhds_unique hl intLim
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  have init := eqn a ⟨le_rfl,hab⟩
  refine ⟨by simpa using init,eqn,?_⟩
  intro t ht
  haveI : Fact (t ∈ Icc a b) := ⟨ht⟩
  have integrable : IntervalIntegrable G volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact cg.mono (Icc_subset_Icc_right ht.2)
  have deriv : HasDerivWithinAt (fun r => ∫ s in a..r, G s) (G t) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right integrable
      (cg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cg t ht)
  exact (deriv.const_add initial).congr_of_mem eqn ht

#print axioms moving_cutoff
#print axioms cutoff_of_dense
#print axioms solve_from_cutoffs
end
end Schlafli.GalerkinLimit
