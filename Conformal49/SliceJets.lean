import Conformal49.IntegralJets

/-! Spatial derivatives at a fixed direction are restrictions of the joint
space-direction derivatives. No constants depend on the direction. -/
namespace Conformal49.SliceJets
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bound {U : Set (X × Y)} (uo : IsOpen U) {f : X × Y → V} (hf : ContDiffOn ℝ ∞ f U)
    (s : ℕ) {x : X} {η : Y} (hx : (x,η) ∈ U) :
    ‖iteratedFDeriv ℝ s (fun y => f (y,η)) x‖ ≤ ‖iteratedFDeriv ℝ s f (x,η)‖ := by
  let L := ContinuousLinearMap.inl ℝ X Y
  let a : X × Y := (0,η)
  let h (p : X × Y) := f (p+a)
  let O := (fun p : X × Y => p+a) ⁻¹' U
  have oo : IsOpen O := uo.preimage (continuous_id.add continuous_const)
  have sh : ContDiffOn ℝ ∞ h O := hf.comp (contDiffOn_id.add contDiffOn_const) (fun _ hz => hz)
  have point (y : X) : L y + a = (y,η) := by simp [L,a]
  have mem : L x ∈ O := by simpa only [O,mem_preimage,point] using hx
  have pre := oo.preimage L.continuous
  have eqn := L.iteratedFDerivWithin_comp_right sh oo.uniqueDiffOn pre.uniqueDiffOn mem (i := s) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen s pre mem,iteratedFDerivWithin_of_isOpen s oo mem] at eqn
  have same : h ∘ L = fun y => f (y,η) := by funext y; exact congrArg f (point y)
  rw [← same,eqn]
  have nL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun y => by simp [L,Prod.norm_def])
  have bound := (iteratedFDeriv ℝ s h (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  apply bound.trans
  rw [Finset.prod_const,Finset.card_fin]
  have hpow : ‖L‖^s ≤ 1 := pow_le_one₀ L.opNorm_nonneg nL
  apply (mul_le_of_le_one_right (norm_nonneg _) hpow).trans_eq
  dsimp only [h]
  rw [iteratedFDeriv_comp_add_right,point]

end
end Conformal49.SliceJets
