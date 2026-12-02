import Conformal49.ScaledJets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth cutoffs between concentric sup-norm balls. Changing the transition
width costs one inverse width per derivative, uniformly in the radius. -/
namespace Conformal49.NewtonSpatialMask
open Set Filter Metric PhysicalJetBounds ScaledJets
open TorusFourier
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

private theorem transition_bound (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ k ≤ n, ∀ y : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition y‖ ≤ D := by
  obtain ⟨C,cn,bd⟩ := FiniteModelFamily.compact_jets univ isOpen_univ Real.smoothTransition
    Real.smoothTransition.contDiff.contDiffOn (Icc (0:ℝ) 1) isCompact_Icc (subset_univ _) n
  refine ⟨max C 1,zero_le_one.trans (le_max_right ..),?_⟩
  intro k hk y
  by_cases inside : y ∈ Icc (0:ℝ) 1
  · exact (bd y inside k hk).trans (le_max_left ..)
  · have outside : y < 0 ∨ 1 < y := by simpa only [mem_Icc,not_and_or,not_le] using inside
    obtain ⟨c,hc,eqn⟩ : ∃ c : ℝ, ‖c‖ ≤ 1 ∧ Real.smoothTransition =ᶠ[𝓝 y] (fun _ => c) := by
      rcases outside with lo | hi
      · exact ⟨0,by norm_num,(gt_mem_nhds lo).mono fun z hz => Real.smoothTransition.zero_of_nonpos hz.le⟩
      · exact ⟨1,by norm_num,(lt_mem_nhds hi).mono fun z hz => Real.smoothTransition.one_of_one_le hz.le⟩
    have eqU : Real.smoothTransition =ᶠ[𝓝[univ] y] (fun _ => c) := by simpa using eqn
    have jet := eqU.iteratedFDerivWithin_eq (𝕜 := ℝ) eqn.eq_of_nhds k
    simp only [iteratedFDerivWithin_univ] at jet
    rw [jet]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hc.trans (le_max_right C 1)
    | succ k => rw [iteratedFDeriv_succ_const]; simpa using (zero_le_one.trans (le_max_right C 1))

def edge (c p : ℝ) (i : Fin 4) (x : X) := Real.smoothTransition (c+p*x i)

theorem edge_smooth (c p : ℝ) (i : Fin 4) : ContDiff ℝ ∞ (edge c p i) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i)))

private theorem edge_bound (n : ℕ) {D : ℝ}
    (bd : ∀ k ≤ n, ∀ y : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition y‖ ≤ D)
    (c p : ℝ) (i : Fin 4) {Q : ℝ} (cap : ‖p‖ ≤ Q) : ScaledJets.On univ (edge c p i) n Q D := by
  let L := p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have ln : ‖L‖ ≤ Q := (L.opNorm_le_bound (norm_nonneg p) (fun x => by
    change ‖p*x i‖ ≤ ‖p‖*‖x‖
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _))).trans cap
  let h := fun t : ℝ => Real.smoothTransition (c+t)
  have sh : ContDiff ℝ ∞ h := Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  intro k hk x _
  have j := InverseJetBounds.pull_linear isOpen_univ sh.contDiffOn L k (mem_univ (L x))
  have e : ‖iteratedFDeriv ℝ k h (L x)‖ ≤ D := by
    dsimp only [h]
    rw [iteratedFDeriv_comp_add_left]
    exact bd k hk _
  exact j.trans (mul_le_mul e (pow_le_pow_left₀ L.opNorm_nonneg ln _) (pow_nonneg L.opNorm_nonneg _)
    ((norm_nonneg _).trans e))

def axisMask (i : Fin 4) (r w : ℝ) (x : X) :=
  edge ((r+w)/w) w⁻¹ i x * edge ((r+w)/w) (-w⁻¹) i x

def mask (r w : ℝ) (x : X) := ∏ i : Fin 4, axisMask i r w x

theorem smooth (r w : ℝ) : ContDiff ℝ ∞ (mask r w) :=
  contDiff_prod (fun i _ => (edge_smooth _ _ i).mul (edge_smooth _ _ i))

theorem one_on {r w : ℝ} (wp : 0 < w) {x : X} (hx : x ∈ closedBall 0 r) : mask r w x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have plus : 1 ≤ (r+w)/w+w⁻¹*x i := by
    rw [←div_eq_inv_mul,←add_div,le_div_iff₀ wp]; linarith
  have minus : 1 ≤ (r+w)/w+ -w⁻¹*x i := by
    rw [neg_mul,←div_eq_inv_mul,←sub_eq_add_neg,←sub_div,le_div_iff₀ wp]; linarith
  simp only [axisMask,edge,Real.smoothTransition.one_of_one_le plus,Real.smoothTransition.one_of_one_le minus,one_mul]

theorem off {r w : ℝ} (rn : 0 ≤ r) (wp : 0 < w) {x : X} (hx : x ∉ closedBall 0 (r+w)) : mask r w x = 0 := by
  have h : ∃ i, r+w < ‖x i‖ := by
    by_contra! small
    exact hx (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (add_nonneg rn wp.le)).mpr small))
  obtain ⟨i,big⟩ := h
  change r+w < |x i| at big
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases lt_abs.mp big with hi | lo
  · have z : (r+w)/w+ -w⁻¹*x i ≤ 0 := by
      rw [neg_mul,←div_eq_inv_mul,←sub_eq_add_neg,←sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) wp.le
    simp only [axisMask,edge,Real.smoothTransition.zero_of_nonpos z,mul_zero]
  · have z : (r+w)/w+w⁻¹*x i ≤ 0 := by
      rw [←div_eq_inv_mul,←add_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) wp.le
    simp only [axisMask,edge,Real.smoothTransition.zero_of_nonpos z,zero_mul]

theorem uniform (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r w : ℝ, 0 < w → ∀ Q ≥ 1, w⁻¹ ≤ Q →
    ScaledJets.On univ (mask r w) n Q C := by
  obtain ⟨D,dn,bd⟩ := transition_bound n
  let A := 2^n*D*D
  have an : 0 ≤ A := by dsimp [A]; positivity
  have sets (s : Finset (Fin 4)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r w : ℝ, 0 < w → ∀ Q ≥ 1, w⁻¹ ≤ Q →
      ScaledJets.On univ (fun x => ∏ i ∈ s, axisMask i r w x) n Q C := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,zero_le_one,?_⟩
      intro r w wp Q q1 cap k _ x _
      simp only [Finset.prod_empty]
      cases k with
      | zero => simp
      | succ k => rw [iteratedFDeriv_succ_const]; simpa using pow_nonneg (zero_le_one.trans q1) (k+1)
    | @insert i s fresh ih =>
      obtain ⟨C,cn,prev⟩ := ih
      refine ⟨2^n*A*C,by positivity,?_⟩
      intro r w wp Q q1 cap
      have wn : ‖w⁻¹‖ ≤ Q := by simpa only [Real.norm_eq_abs,abs_of_nonneg (inv_pos.mpr wp).le] using cap
      have en := edge_bound n bd ((r+w)/w) w⁻¹ i wn
      have ep := edge_bound n bd ((r+w)/w) (-w⁻¹) i ((norm_neg _).le.trans wn)
      have sa (i : Fin 4) : ContDiff ℝ ∞ (axisMask i r w) := (edge_smooth _ _ i).mul (edge_smooth _ _ i)
      have a : ScaledJets.On univ (axisMask i r w) n Q A :=
        ScaledJets.mul isOpen_univ (edge_smooth _ _ i).contDiffOn (edge_smooth _ _ i).contDiffOn
          (zero_le_one.trans q1) dn dn en ep
      simpa only [Finset.prod_insert fresh] using ScaledJets.mul isOpen_univ (sa i).contDiffOn
        (contDiff_prod (fun j _ => sa j)).contDiffOn (zero_le_one.trans q1) an cn a (prev r w wp Q q1 cap)
  exact sets Finset.univ

end
end Conformal49.NewtonSpatialMask
