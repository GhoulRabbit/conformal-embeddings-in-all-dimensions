import Conformal49.SmoothContraction
import Conformal49.ImplicitJetBounds

/-! A fixed contraction margin gives a uniform inverse-derivative bound for
the graph equation. The parameter derivative need only have a finite bound.
The estimate holds at the same point on any parameterized fixed graph. -/
namespace Conformal49.ContractionBlock
open Set Filter SmoothContraction
open scoped Topology ContDiff NNReal
noncomputable section
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem inverse_bound {A : P × Y → Y} {p : P} {y : Y} (hs : ContDiffAt ℝ ∞ A (p,y))
    (hk : ContractingWith (1/2 : ℝ≥0) (fun v => A (p,v))) {M : ℝ}
    (hM : ‖fderiv ℝ A (p,y)‖ ≤ M) :
    IsUnit (fderiv ℝ (residual A) (p,y)) ∧
      ‖Ring.inverse (fderiv ℝ (residual A) (p,y))‖ ≤ 2*(1+M) := by
  let D := fderiv ℝ A (p,y)
  let J := fderiv ℝ (residual A) (p,y)
  obtain ⟨e,de⟩ := residual_equiv hs hk
  have unit : IsUnit J := by
    rw [show J = e.toContinuousLinearMap from de.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ (P × Y) |>.symm e,rfl⟩
  have dA := (hs.differentiableAt (by simp)).hasFDerivAt
  have dJ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,y))).prodMk (hasFDerivAt_snd.sub dA)
  have Jval (v : P × Y) : J v = (v.1,v.2-D v) := congrArg (fun T : (P × Y) →L[ℝ] (P × Y) => T v) dJ.fderiv
  let inr := ContinuousLinearMap.inr ℝ P Y
  have incl : HasFDerivAt (fun v : Y => (p,v)) inr y := (hasFDerivAt_const p y).prodMk (hasFDerivAt_id y)
  have fibre := (dA.comp y incl).fderiv
  have half : ‖D.comp inr‖ ≤ (1/2:ℝ) := by
    rw [← fibre]
    exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hk.2
  have mn : 0 ≤ M := (norm_nonneg D).trans hM
  refine ⟨unit,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro w
  let v := Ring.inverse J w
  have hit : J v = w := congrArg (fun T : (P × Y) →L[ℝ] (P × Y) => T w) (Ring.mul_inverse_cancel J unit)
  have hx₀ := congrArg (fun u : P × Y => u.1) ((Jval v).symm.trans hit)
  have hx : v.1 = w.1 := hx₀
  have hy : v.2 - D v = w.2 := congrArg Prod.snd ((Jval v).symm.trans hit)
  have split : D v = D (v.1,0) + D (0,v.2) := by
    rw [← map_add]; congr 1; ext <;> simp
  have d0 : ‖D (v.1,0)‖ ≤ M*‖w‖ := by
    apply (D.le_opNorm _).trans
    have np : ‖(v.1,(0:Y))‖ ≤ ‖w‖ := by simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),hx] using norm_fst_le w
    exact mul_le_mul hM np (norm_nonneg _) mn
  have dy : ‖D (0,v.2)‖ ≤ (1/2:ℝ)*‖v.2‖ :=
    ((D.comp inr).le_opNorm v.2).trans (mul_le_mul_of_nonneg_right half (norm_nonneg _))
  have vbound : ‖v.2‖ ≤ ‖w‖ + (M*‖w‖+(1/2:ℝ)*‖v.2‖) := by
    calc
      _ = ‖w.2+D v‖ := congrArg norm (sub_eq_iff_eq_add.mp hy)
      _ ≤ ‖w.2‖+‖D v‖ := norm_add_le .. 
      _ ≤ _ := add_le_add (norm_snd_le _) (by rw [split]; exact (norm_add_le ..).trans (add_le_add d0 dy))
  change max ‖v.1‖ ‖v.2‖ ≤ 2*(1+M)*‖w‖
  apply max_le
  · rw [hx]; exact (norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  · linarith

end
end Conformal49.ContractionBlock
