import Schlafli.DifferentiatedGalerkinData
import Schlafli.SmoothGalerkinLimitTrials

namespace Schlafli.DifferentiatedGalerkinFamily
open PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin DifferentiatedGalerkinTame
open DifferentiatedGalerkinClosed DifferentiatedGalerkinData SmoothGalerkinLimit SmoothGalerkinLimitTrials
open Set
noncomputable section

private theorem comparable (k : Mode) : growth k ≤ rho k := by
  simp only [growth,rho,Fin.sum_univ_two,Nat.cast_add,Nat.cast_one,Nat.cast_max,Int.cast_natAbs,Int.cast_abs]
  apply add_le_add_left
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem component {W : Finset Mode} (k : Comps) (s : ℕ) (u : State W) :
    (∑ n : W, (‖u (k,n)‖*growth n.val^s)^2) ≤ sobMass (s+1) u := by
  unfold sobMass; rw [mass_sum]
  apply Finset.sum_le_sum; intro n _
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ‖multiplier (sob (s+1)) u (i,n)‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k))
  have r : 1≤rho n := by unfold rho; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  simp only [multiplier,sob,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans r) _)]
  apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (growth_pos _).le _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (growth_pos _).le (comparable n) _).trans
    (pow_le_pow_right₀ r (Nat.le_succ s))) (norm_nonneg _)

/-- Smooth physical coefficients and order-zero energy forms uniform over the windows
yield the exact Sobolev assumption consumed by the physical closed-slab Galerkin limit. -/
theorem family {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, k∈W n → |σ n k|≤1)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p k, ContDiffOn ℝ Order (fun t => A t j p k) (Icc a b))
    (hb : ∀ p k, ContDiffOn ℝ Order (fun t => B t p k) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b))
    (S D : ℕ → ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (forms : ∀ n, Forms (a:=a) (b:=b) (W n) (S n) (D n) (σ n) A B c M G H)
    (P F : ℕ → ℝ)
    (data : ∀ m, 0<m → ∀ r∈Icc a b, DataAt m (A r) (B r) (f r) (P m) (F m)) :
    ∃ u : ∀ n, ℝ → State (W n), (∀ n, u n a=0) ∧ (∀ n, ContDiffOn ℝ Order (u n) (Icc a b)) ∧
      (∀ n r, r∈Icc a b → HasDerivWithinAt (u n) (velocity (σ n) (A r) (B r) (u n r)+force (σ n) (f r)) (Icc a b) r) ∧
      Sobolev (a:=a) (b:=b) W u := by
  classical
  choose u ini sm eqn all using (fun n => physical_uniform hab (W n) (σ n) (hs n) A B f ha hb hf (S n) (D n) hc hm hg hh (forms n))
  refine ⟨u,ini,sm,eqn,?_⟩
  intro s
  let low := coefficientBound 1 (P 1)
  let high := coefficientBound (s+1) (P (s+1))
  let base := baseBound a b c G H M low (sourceBound 1 (F 1))
  let K := (G+H+M+M*(2*scale s*low))/c
  let R := M*(2*(scale s*high*base+sourceBound (s+1) (F (s+1))))
  let g (t : ℝ) := gronwallBound 0 K R (t-a)
  have cg : Continuous g := (continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_gronwallBound 0 K R t).continuousAt).comp (continuous_id.sub continuous_const)
  have Bnd := (isCompact_Icc : IsCompact (Icc a b)).bddAbove_image cg.continuousOn
  obtain ⟨L,leL⟩ := Bnd
  refine ⟨Real.sqrt (max 0 (L/c)),Real.sqrt_nonneg _,?_⟩
  intro n t ht i
  have step := all n s (P 1) (P (s+1)) (F 1) (F (s+1)) (fun r hr => ⟨data 1 (by decide) r hr,data _ (by omega) r hr⟩) t ht
  change c*sobMass (s+1) (u n t) ≤ g t at step
  have upper : sobMass (s+1) (u n t) ≤ L/c := (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (step.trans (leL (mem_image_of_mem g ht))))
  rw [Real.sq_sqrt (le_max_left _ _)]
  exact (component i s (u n t)).trans (upper.trans (le_max_right _ _))

#print axioms family
end
end Schlafli.DifferentiatedGalerkinFamily
