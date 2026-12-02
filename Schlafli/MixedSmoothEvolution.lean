import Schlafli.SmoothGalerkinLimitPDE
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Asymptotics.Defs

namespace Schlafli.MixedSmoothEvolution
open Set Filter Asymptotics
open scoped Topology ContDiff
noncomputable section

/-- The time derivative in the norm of continuous fields and the spatial derivative at
a fixed time give the full Fréchet derivative in a real spatial chart. -/
theorem joint_derivative {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → C(K,ℂ)) (V : C(K,ℂ)) (p : E → K) (x : E) (t : ℝ) (L : E →L[ℝ] ℂ)
    (time : HasDerivAt U V t) (space : HasFDerivAt (fun y => U t (p y)) L x)
    (chart : ContinuousAt p x) :
    HasFDerivAt (fun y : ℝ × E => U y.1 (p y.2))
      (((ContinuousLinearMap.fst ℝ ℝ E).smulRight (V (p x))) + L.comp (ContinuousLinearMap.snd ℝ ℝ E)) (t,x) := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply isLittleO_iff.mpr
  intro ε he
  have ep : 0 < ε/3 := by linarith
  have T := (hasFDerivAt_iff_isLittleO_nhds_zero.mp time.hasFDerivAt).bound ep
  have X := (hasFDerivAt_iff_isLittleO_nhds_zero.mp space).bound ep
  have projT : Tendsto (fun h : ℝ × E => h.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have projX : Tendsto (fun h : ℝ × E => h.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have mov : Tendsto (fun h : ℝ × E => x+h.2) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add projX
  have close := (Metric.tendsto_nhds.mp (V.continuous.continuousAt.tendsto.comp (chart.tendsto.comp mov)) (ε/3) ep)
  filter_upwards [projT.eventually T,projX.eventually X,close] with h hT hX hV
  let y := p (x+h.2)
  let a := U (t+h.1) y - U t y - h.1 • V y
  let b := h.1 • (V y-V (p x))
  let c := U t y-U t (p x)-L h.2
  have h1 : ‖a‖ ≤ (ε/3)*‖h.1‖ := by
    exact (ContinuousMap.norm_coe_le_norm (U (t+h.1)-U t-h.1 • V) y).trans hT
  have h2 : ‖b‖ ≤ (ε/3)*‖h.1‖ := by
    rw [show ‖b‖ = ‖h.1‖*‖V y-V (p x)‖ from norm_smul _ _,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa only [dist_eq_norm,Function.comp_apply] using hV)) (norm_nonneg _)
  have h3 : ‖c‖ ≤ (ε/3)*‖h.2‖ := hX
  change ‖U (t+h.1) y-U t (p x)-(h.1 • V (p x)+L h.2)‖ ≤ _
  rw [show U (t+h.1) y-U t (p x)-(h.1 • V (p x)+L h.2)=a+b+c by dsimp [a,b,c]; ring]
  have total := (norm_add_le (a+b) c).trans (add_le_add_right (norm_add_le a b) _)
  apply total.trans
  rw [Prod.norm_def]
  nlinarith only [h1,h2,h3,mul_le_mul_of_nonneg_left (le_max_left ‖h.1‖ ‖h.2‖) ep.le,
    mul_le_mul_of_nonneg_left (le_max_right ‖h.1‖ ‖h.2‖) ep.le]

/-- A differentiated linear PDE gives one such finite identity for each spatial
derivative. Induction in one common differentiability order recovers joint smoothness. -/
theorem smooth_hierarchy {I P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ω : Set P) (hΩ : IsOpen Ω) (U : I → P → ℂ) (nbr : I → Finset I)
    (source : I → P → P →L[ℝ] ℂ) (A : I → I → P → ℂ →L[ℝ] (P →L[ℝ] ℂ))
    (sourceSmooth : ∀ i, ContDiffOn ℝ ∞ (source i) Ω)
    (coeffSmooth : ∀ i, ∀ j ∈ nbr i, ContDiffOn ℝ ∞ (A i j) Ω)
    (eqn : ∀ i x, x ∈ Ω → HasFDerivAt (U i)
      (source i x + ∑ j ∈ nbr i, A i j x (U j x)) x) :
    ∀ i, ContDiffOn ℝ ∞ (U i) Ω := by
  have levels (n : ℕ) : ∀ i, ContDiffOn ℝ n (U i) Ω := by
    induction n with
    | zero =>
      intro i
      exact contDiffOn_zero.mpr (fun x hx => (eqn i x hx).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro i
      rw [show ((n+1 : ℕ):WithTop ℕ∞) = (n:WithTop ℕ∞)+1 by norm_num, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hΩ.uniqueDiffOn]
      refine ⟨?_,fun x => source i x + ∑ j ∈ nbr i, A i j x (U j x),?_,fun x hx => (eqn i x hx).hasFDerivWithinAt⟩
      · simp
      · exact ((contDiffOn_infty.mp (sourceSmooth i)) n).add (ContDiffOn.sum (fun j hj =>
          ((contDiffOn_infty.mp (coeffSmooth i j hj)) n).clm_apply (ih j)))
  exact fun i => contDiffOn_infty.mpr (fun n => levels n i)

#print axioms joint_derivative
#print axioms smooth_hierarchy
end
end Schlafli.MixedSmoothEvolution
