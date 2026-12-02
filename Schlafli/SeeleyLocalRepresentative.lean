import Schlafli.SeeleyDataEnergy

namespace Schlafli.SeeleyNewtonTorus
open Set Filter SeeleyCube NewtonFourierTail NewtonTorusSmoothing
open scoped ContDiff Topology
noncomputable section

def shoulder (t : ℝ) := Real.smoothTransition (1000*t+9) * Real.smoothTransition (9-1000*t)
def localWeight (x : P) := ∏ i : Fin 3, shoulder (x i)
def solveBall := Metric.ball (0:P) (1/100:ℝ)

theorem shoulderSmooth : ContDiff ℝ ∞ shoulder :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem localWeightSmooth : ContDiff ℝ ∞ localWeight := by
  have eq : localWeight = fun x : P => shoulder (x 0)*shoulder (x 1)*shoulder (x 2) := by
    funext x; unfold localWeight; rw [Fin.prod_univ_three]
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun x : P => shoulder (x i)) :=
    shoulderSmooth.comp (ContinuousLinearMap.proj i : P →L[ℝ] ℝ).contDiff
  rw [eq]; exact ((h 0).mul (h 1)).mul (h 2)

theorem weight_one {x : P} (hx : x ∈ domain) : localWeight x=1 := by
  apply Finset.prod_eq_one; intro i _
  have a := (hx i).1; have b := (hx i).2
  simp [shoulder, Real.smoothTransition.one_of_one_le (show 1 ≤ 1000*x i+9 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 9-1000*x i by linarith)]

private theorem weight_support : Function.support localWeight ⊆
    Icc (fun _ : Fin 3 => -(9:ℝ)/1000) (fun _ => (9:ℝ)/1000) := by
  intro x hx; by_contra hn
  have h : ∃ i : Fin 3, x i < -9/1000 ∨ 9/1000 < x i := by
    by_contra! h; exact hn ⟨fun i => (h i).1,fun i => (h i).2⟩
  obtain ⟨i,hi⟩ := h; apply hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h|h
  · simp [shoulder,Real.smoothTransition.zero_of_nonpos (show 1000*x i+9 ≤ 0 by linarith)]
  · simp [shoulder,Real.smoothTransition.zero_of_nonpos (show 9-1000*x i ≤ 0 by linarith)]

theorem compactWeight : HasCompactSupport localWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc weight_support

theorem tsupport_inside : tsupport localWeight ⊆ solveBall := by
  intro x hx
  have box := closure_minimal weight_support isClosed_Icc hx
  have n : ‖x‖ ≤ (9:ℝ)/1000 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [box.1 i],box.2 i⟩)
  change dist x 0 < (1:ℝ)/100; rw [dist_zero_right]; linarith

theorem weight_near {x : P} (hx : x ∈ domain) : localWeight =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
  have each (i : Fin 3) : ∀ᶠ y in 𝓝 x, y i ∈ Ioo (-(8:ℝ)/1000) (8/1000) :=
    (continuous_apply i).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith [(hx i).1]) (by linarith [(hx i).2]))
  filter_upwards [eventually_all.mpr each] with y hy
  apply Finset.prod_eq_one; intro i _
  have a := (hy i).1; have b := (hy i).2
  simp [shoulder,Real.smoothTransition.one_of_one_le (show 1 ≤ 1000*y i+9 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 9-1000*y i by linarith)]

/-- Local rough values outside the solving neighborhood cause no global
smoothness assumption in the data extension. -/
theorem smoothRepresentativeGerm (f : P → ℝ) (hf : ContDiffOn ℝ ∞ f solveBall) :
    ∃ g : P → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x ∈ domain, f =ᶠ[𝓝 x] g := by
  let g := fun x => localWeight x • f x
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x => ?_),compactWeight.smul_right,fun x hx => ?_⟩
  · by_cases h : x ∈ solveBall
    · exact localWeightSmooth.contDiffAt.smul (hf.contDiffAt (Metric.isOpen_ball.mem_nhds h))
    · have hn : x ∉ tsupport localWeight := fun m => h (tsupport_inside m)
      have e : g =ᶠ[𝓝 x] (0:P → ℝ) := by
        filter_upwards [(not_mem_tsupport_iff_eventuallyEq.mp hn)] with y hy
        change localWeight y=0 at hy; simp [g,hy]
      exact contDiffAt_const.congr_of_eventuallyEq e
  · filter_upwards [weight_near hx] with y hy; change localWeight y=1 at hy; simp [g,hy]

theorem smoothRepresentative (f : P → ℝ) (hf : ContDiffOn ℝ ∞ f solveBall) :
    ∃ g : P → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn f g domain := by
  obtain ⟨g,h,c,q⟩ := smoothRepresentativeGerm f hf
  exact ⟨g,h,c,fun x hx => (q x hx).eq_of_nhds⟩

theorem extendData_energy_local (v : ConcreteNewtonStage.Data) (i j : Fin 3)
    (h : ContDiffOn ℝ ∞ (v i j) solveBall) (k : ℕ) : Summable (mass k (coeff (extendData v i j))) := by
  obtain ⟨g,hg,_,eq⟩ := smoothRepresentative _ h
  exact extendData_energy v i j g hg eq k

#print axioms extendData_energy_local
end
end Schlafli.SeeleyNewtonTorus
