import Conformal49.VolterraSegments
import Conformal49.InverseJetBounds

/-! Evaluation detects the norm of every derivative of a path-valued map.
Consequently taking samples on a straight segment costs no derivatives or
constant, and composition on paths has the same pointwise derivative bound. -/
namespace Conformal49.PathJetBounds
open Set Filter Metric TimeIntegration PathComposition VolterraSegments
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 500000
variable {K X Y : Type} [TopologicalSpace K] [CompactSpace K]
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem by_evaluation {F : X → C(K,Y)} {x : X} (sF : ContDiffAt ℝ ∞ F x) (n : ℕ) (M : ℝ)
    (hm : 0 ≤ M) (bound : ∀ s : K, ‖iteratedFDeriv ℝ n (fun p => F p s) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n F x‖ ≤ M := by
  apply ContinuousMultilinearMap.opNorm_le_bound hm
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg hm (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).mpr
  intro s
  let ev : C(K,Y) →L[ℝ] Y := ContinuousMap.evalCLM ℝ s
  have eqn := ev.iteratedFDeriv_comp_left sF (i := n) (WithTop.coe_le_coe.mpr le_top)
  have value := congrArg (fun D : X [×n]→L[ℝ] Y => D v) eqn
  change (iteratedFDeriv ℝ n (fun p => F p s) x) v = (iteratedFDeriv ℝ n F x v) s at value
  rw [← value]
  exact ((iteratedFDeriv ℝ n (fun p => F p s) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (bound s) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem post_bound [ProperSpace X] {f : X → Y} (sf : ContDiff ℝ ∞ f) (u : C(K,X))
    (n : ℕ) (M : ℝ) (hm : 0 ≤ M) (bound : ∀ s, ‖iteratedFDeriv ℝ n f (u s)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (post f sf.continuous) u‖ ≤ M := by
  apply by_evaluation (post_smooth sf).contDiffAt n M hm
  intro s
  let ev : C(K,X) →L[ℝ] X := ContinuousMap.evalCLM ℝ s
  have b := InverseJetBounds.pull_nonexpansive isOpen_univ sf.contDiffOn ev
    (fun y => y.norm_coe_le_norm s) n (x := u) (mem_univ _)
  exact b.trans (bound s)

theorem samples_bound [FiniteDimensional ℝ X] [ProperSpace X] {T : ℝ} {B : Set X} (bo : IsOpen B)
    {A : ℝ × X → Y} (sA : ContDiffOn ℝ ∞ A (domain T B)) {z : ℝ × X} (hz : z ∈ domain T B)
    (n : ℕ) (M : ℝ) (hm : 0 ≤ M) (along : ∀ s : Time, ‖iteratedFDeriv ℝ n A ((s:ℝ)*z.1,z.2)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (samples A) z‖ ≤ M := by
  have op : IsOpen (domain T B) := isOpen_Ioo.prod bo
  apply by_evaluation ((samples_smooth bo sA).contDiffAt (op.mem_nhds hz)) n M hm
  intro s
  let L : (ℝ × X) →L[ℝ] (ℝ × X) :=
    ((s:ℝ) • ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)
  have ln (y : ℝ × X) : ‖L y‖ ≤ ‖y‖ := by
    change max ‖(s:ℝ)*y.1‖ ‖y.2‖ ≤ max ‖y.1‖ ‖y.2‖
    apply max_le_max _ le_rfl
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  have b := InverseJetBounds.pull_nonexpansive op sA L ln n (segment_mem hz s)
  have same : EqOn (fun q => samples A q s) (A ∘ L) (domain T B) := fun q hq => samples_apply sA.continuousOn hq s
  have d := same.iteratedFDerivWithin (𝕜 := ℝ) n hz
  rw [iteratedFDerivWithin_of_isOpen n op hz,iteratedFDerivWithin_of_isOpen n op hz] at d
  rw [d]
  exact b.trans (along s)

end
end Conformal49.PathJetBounds
