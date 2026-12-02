import Conformal49.UniformFlow
import Conformal49.CutoffJetEstimates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! One spatial and frequency cutoff for an entire family of Hamilton fields.
Only uniform bounds on the field and its first derivative enter the global
Lipschitz constant. -/
namespace Conformal49.UniformCutoff
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def outer (R : ℝ) : Set (E × E) := ball 0 R ×ˢ ball 0 4
def inner (R : ℝ) : Set (E × E) := closedBall 0 (R/2) ×ˢ closedBall 0 2

theorem extend_controlled {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      ∀ v : E × E → E × E, ContDiffOn ℝ ∞ v (outer R) →
      (∀ x ∈ outer R, ‖v x‖ ≤ M ∧ ‖fderiv ℝ v x‖ ≤ M) →
      ∃ f : E × E → E × E, ContDiff ℝ ∞ f ∧ EqOn f v (inner R) ∧ (∀ q, ‖f q‖ ≤ M) ∧
        (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) ∧ ∀ n D, 0 ≤ D → PhysicalJetBounds.JetsOn (outer R) v n D →
          PhysicalJetBounds.JetsOn univ f n (B n*D) := by
  let b : ContDiffBump (0:E) := ⟨R/2,3*R/4,half_pos hR,by linarith⟩
  let c : ContDiffBump (0:E) := ⟨2,3,by norm_num,by norm_num⟩
  let χ (q : E × E) := b q.1 * c q.2
  have sc : ContDiff ℝ ∞ χ := (b.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd)
  have unit (q : E × E) : ‖χ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg b.nonneg c.nonneg)]
    exact mul_le_one₀ b.le_one c.nonneg c.le_one
  let S := closedBall (0:E) b.rOut ×ˢ closedBall (0:E) c.rOut
  have compact : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have inside : S ⊆ outer R := fun _ h =>
    ⟨closedBall_subset_ball (show b.rOut < R by dsimp [b]; linarith) h.1,
      closedBall_subset_ball (show c.rOut < 4 by norm_num [c]) h.2⟩
  have zero' {q : E × E} (hq : q ∉ S) : χ q = 0 := by
    by_cases h : q.1 ∈ closedBall (0:E) b.rOut
    · have off : q.2 ∉ closedBall (0:E) c.rOut := fun m => hq ⟨h,m⟩
      have z : c q.2 = 0 := c.zero_of_le_dist (le_of_lt (lt_of_not_ge (fun hb => off hb)))
      simp [χ,z]
    · have z : b q.1 = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge (fun hb => h hb)))
      simp [χ,z]
  obtain ⟨D,db⟩ := compact.exists_bound_of_continuousOn (sc.continuous_fderiv (by simp)).continuousOn
  let K := M + max 0 D * M
  have hK : 0 ≤ K := add_nonneg hM (mul_nonneg (le_max_left _ _) hM)
  have uo : IsOpen (outer (E := E) R) := isOpen_ball.prod isOpen_ball
  choose B nn higher using fun n => CutoffJetEstimates.bounded (Y := E × E) uo compact inside χ sc
    (fun q hq => zero' hq) n
  refine ⟨K,hK,B,nn,?_⟩
  intro v sv bounds
  let f (q : E × E) := χ q • v q
  have op : IsOpen (outer (E := E) R) := isOpen_ball.prod isOpen_ball
  have off {q : E × E} (hq : q ∉ S) : f =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hq] with x hx
    change χ x • v x = 0
    rw [zero' hx,zero_smul]
  have global : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr (fun q => by
    by_cases hq : q ∈ S
    · exact sc.contDiffAt.smul (sv.contDiffAt (op.mem_nhds (inside hq)))
    · exact contDiffAt_const.congr_of_eventuallyEq (off hq))
  have bd (q : E × E) : ‖fderiv ℝ f q‖ ≤ K := by
    by_cases hq : q ∈ S
    · have da := (sv.contDiffAt (op.mem_nhds (inside hq))).differentiableAt (by simp)
      have estimate := bounds q (inside hq)
      rw [show fderiv ℝ f q = _ from fderiv_smul (sc.differentiable (by simp) q) da]
      apply (norm_add_le _ _).trans
      rw [norm_smul (χ q) (fderiv ℝ v q),ContinuousLinearMap.norm_smulRight_apply]
      have first := mul_le_mul (unit q) estimate.2 (norm_nonneg _) zero_le_one
      have last := mul_le_mul ((db q hq).trans (le_max_right 0 D)) estimate.1 (norm_nonneg _) (le_max_left _ _)
      simpa only [one_mul,K] using add_le_add first last
    · have zeroD := (off hq).fderiv_eq (𝕜 := ℝ)
      simpa [zeroD] using hK
  refine ⟨f,global,?_,?_,fun x y => (convex_univ : Convex ℝ (univ : Set (E × E))).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => global.differentiable (by simp) q) (fun q _ => bd q) (mem_univ y) (mem_univ x),
    fun n D dn jv => higher n v sv D dn jv⟩
  · intro q hq
    change (b q.1*c q.2) • v q = v q
    rw [b.one_of_mem_closedBall hq.1,c.one_of_mem_closedBall hq.2,one_mul,one_smul]
  · intro q
    by_cases hq : q ∈ S
    · change ‖χ q • v q‖ ≤ M
      rw [norm_smul]
      simpa only [one_mul] using mul_le_mul (unit q) (bounds q (inside hq)).1 (norm_nonneg _) zero_le_one
    · rw [(off hq).self_of_nhds,norm_zero]; exact hM

theorem extend {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : E × E → E × E, ContDiffOn ℝ ∞ v (outer R) →
      (∀ x ∈ outer R, ‖v x‖ ≤ M ∧ ‖fderiv ℝ v x‖ ≤ M) →
      ∃ f : E × E → E × E, ContDiff ℝ ∞ f ∧ EqOn f v (inner R) ∧
        (∀ q, ‖f q‖ ≤ M) ∧ ∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖ := by
  obtain ⟨K,kn,_,_,get⟩ := extend_controlled (E := E) hR hM
  refine ⟨K,kn,?_⟩
  intro v sv low
  obtain ⟨f,sf,agree,sp,lip,_⟩ := get v sv low
  exact ⟨f,sf,agree,sp,lip⟩

end
end Conformal49.UniformCutoff
