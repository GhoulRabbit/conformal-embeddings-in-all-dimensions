import Schlafli.SmoothGalerkinLimitRhs
import Schlafli.PhysicalTimeMultipliers

namespace Schlafli.SmoothGalerkinLimitSpectral
open Set Filter UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitJets SmoothGalerkinLimitRhs SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open scoped Topology
noncomputable section

def Rapid {a b : ℝ} (z : Mode → Trace a b) : Prop :=
  ∀ s : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖z k‖*growth k^s ≤ R

theorem weighted_summable {a b : ℝ} (z : Mode → Trace a b) (h : Rapid z) (q : Mode → ℂ)
    (s : ℕ) {P : ℝ} (hp : 0 ≤ P) (pq : ∀ k, ‖q k‖ ≤ P*growth k^s) :
    Summable (fun k => q k • waveTrace k (z k)) := by
  obtain ⟨R,hR,bound⟩ := h (s+3)
  apply (growth_summable.mul_left (P*R)).of_norm_bounded
  intro k
  rw [norm_smul (q k) (waveTrace k (z k))]
  have wnorm : ‖waveTrace k (z k)‖ ≤ ‖z k‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr; intro x
    change ‖z k x.1*mFourier k x.2‖ ≤ ‖z k‖
    rw [norm_mul]
    exact (mul_le_mul ((z k).norm_coe_le_norm _) (((mFourier k).norm_coe_le_norm _).trans_eq (mFourier_norm (n:=k)))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  refine (mul_le_mul (pq k) wnorm (norm_nonneg _) (mul_nonneg hp (pow_nonneg (growth_pos _).le _))).trans ?_
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (growth_pos _) _)]
  have H := mul_le_mul_of_nonneg_left (bound k) hp
  rw [pow_add] at H; nlinarith only [H]

def sliceMap {a b : ℝ} (t : Time a b) : Slab a b →L[ℂ] Field :=
  LinearMap.mkContinuous
    { toFun := fun v => v.curry t
      map_add' := by intro u v; rfl
      map_smul' := by intro c u; rfl } 1 (by
    intro u; rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x => u.norm_coe_le_norm _))

theorem reconstruction {a b : ℝ} (z : Mode → Trace a b) (h : Rapid z) (q : Mode → ℂ)
    (s : ℕ) {P : ℝ} (hp : 0 ≤ P) (pq : ∀ k, ‖q k‖ ≤ P*growth k^s) (t : Time a b) :
    sliceMap t (field z q) = ∑' k, (q k*z k t) • mFourier k := by
  rw [field,(sliceMap t).map_tsum (weighted_summable z h q s hp pq)]
  apply tsum_congr; intro k; ext x
  change q k*(z k t*mFourier k x) = (q k*z k t)*mFourier k x
  ring

private theorem char_coeff (k n : Mode) : coeff k (mFourier n) = if n=k then 1 else 0 := by
  change innerSL ℂ (mFourierBasis k) (mFourierLp 2 n) = _
  rw [innerSL_apply,← HilbertBasis.repr_apply_apply]
  rw [show mFourierLp 2 n = mFourierBasis n by simp only [coe_mFourierBasis],HilbertBasis.repr_self]
  simp [lp.single_apply,Pi.single_apply,eq_comm]

theorem recover {a b : ℝ} (z : Mode → Trace a b) (h : Rapid z) (q : Mode → ℂ)
    (s : ℕ) {P : ℝ} (hp : 0 ≤ P) (pq : ∀ k, ‖q k‖ ≤ P*growth k^s) (t : Time a b) (k : Mode) :
    coeff k (sliceMap t (field z q)) = q k*z k t := by
  rw [field,(sliceMap t).map_tsum (weighted_summable z h q s hp pq)]
  rw [(coeff k).map_tsum ((sliceMap t).hasSum (weighted_summable z h q s hp pq).hasSum).summable]
  have e (l : Mode) : sliceMap t (q l • waveTrace l (z l)) = (q l*z l t) • mFourier l := by
    ext x; change q l*(z l t*mFourier l x) = _; change _=(q l*z l t)*mFourier l x; ring
  simp_rw [e,map_smul,char_coeff]
  rw [tsum_eq_single k (fun l hl => by simp [hl])]
  simp

/-- For the actual limiting time-dependent Fourier coefficients, applying a
physical spatial multiplier and restricting its reconstructed closed slab
are exactly the same continuous field. -/
theorem multiplier_eq {a b : ℝ} (z : Mode → Trace a b) (h : Rapid z) (q : Mode → ℂ)
    (s : ℕ) {P : ℝ} (hp : 0 ≤ P) (pq : ∀ k, ‖q k‖ ≤ P*growth k^s) (t : Time a b) :
    PhysicalTimeMultipliers.applySymbol q (sliceMap t (field z (fun _ => 1))) =
      sliceMap t (field z q) := by
  rw [reconstruction z h q s hp pq]
  apply tsum_congr
  intro k
  have coefficient := recover z h (fun _ => 1) 0 zero_le_one (fun _ => by simp) t k
  simp only [one_mul] at coefficient
  simp [PhysicalTimeMultipliers.term,coefficient]

#print axioms recover
#print axioms multiplier_eq
end
end Schlafli.SmoothGalerkinLimitSpectral