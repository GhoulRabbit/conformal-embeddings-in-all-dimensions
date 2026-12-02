import Conformal49.ParameterIntegral

/-! Differentiation under a fixed time integral to every order, including
operator-norm bounds with the exact integration length. -/
namespace Conformal49.IntegralJets
open Set Filter MeasureTheory
open ParameterIntegral
open scoped Topology ContDiff Interval
noncomputable section

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem evaluate {U : Set (ℝ × P)} (uo : IsOpen U) {f : ℝ × P → V} (hf : ContDiffOn ℝ ∞ f U)
    {B : Set P} (bo : IsOpen B) {T : ℝ} (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ U)
    (n : ℕ) (v : Fin n → P) {p : P} (hp : p ∈ B) :
    iteratedFDeriv ℝ n (integral T f) p v =
      ∫ s in (0:ℝ)..T, iteratedFDeriv ℝ n f (s,p) (fun i => (0,v i)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    let w : Fin n → P := Fin.tail v
    let d : Fin n → ℝ × P := fun i => (0,w i)
    let J (z : ℝ × P) := iteratedFDeriv ℝ n f z d
    have sn (z : ℝ × P) (hz : z ∈ U) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n f) z :=
      (hf.contDiffAt (uo.mem_nhds hz)).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    have sj : ContDiffOn ℝ ∞ J U := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × P) V d).contDiff.comp_contDiffOn
      (fun z hz => (sn z hz).contDiffWithinAt)
    have si := (local_data uo hf (line p hp)).1
    have sni : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n (integral T f)) p := si.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    have eqn : (fun q => iteratedFDeriv ℝ n (integral T f) q w) =ᶠ[𝓝 p] integral T J := by
      filter_upwards [bo.mem_nhds hp] with q hq
      exact ih w hq
    have under := (local_data uo sj (line p hp)).2 (v 0)
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (sni.differentiableAt (by simp)) w (v 0),
      eqn.fderiv_eq,under]
    apply intervalIntegral.integral_congr
    intro t ht
    simpa only [iteratedFDeriv_succ_apply_left] using
      fderiv_continuousMultilinear_apply_const_apply ((sn (t,p) (line p hp t ht)).differentiableAt (by simp)) d (0,v 0)

theorem norm_bound {U : Set (ℝ × P)} (uo : IsOpen U) {f : ℝ × P → V} (hf : ContDiffOn ℝ ∞ f U)
    {B : Set P} (bo : IsOpen B) {T : ℝ} (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ U)
    (n : ℕ) {p : P} (hp : p ∈ B) {C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ t ∈ uIcc 0 T, ‖iteratedFDeriv ℝ n f (t,p)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (integral T f) p‖ ≤ |T| * C := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (abs_nonneg _) pos)
  intro v
  rw [evaluate uo hf bo line n v hp]
  have est : ∀ t ∈ uIoc 0 T, ‖iteratedFDeriv ℝ n f (t,p) (fun i => (0,v i))‖ ≤ C * ∏ i, ‖v i‖ := by
    intro t ht
    simpa only [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] using
      ContinuousMultilinearMap.le_of_opNorm_le (bound t (uIoc_subset_uIcc ht)) (fun i => ((0:ℝ),v i))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const est
  rw [sub_zero] at h
  exact h.trans_eq (by ring)

end
end Conformal49.IntegralJets
