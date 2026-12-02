import Schlafli.FilteredGenerator
import Schlafli.FiniteHilbertEnergy

namespace Schlafli.FilteredEnergyPair
open FiniteHilbertEnergy GalerkinCoercivity CutoffCommutator FourierSchur FilteredEvolution
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def filterMode (σ : Freq → ℝ) (u : Freq → E) (k : Freq) : E := (σ k : ℂ) • u k

def defect (W : Finset Freq) (S : Kernel E) (σ : Freq → ℝ) (v : Freq → E) (m : Freq) : E :=
  ∑ k ∈ W, (((σ k - σ m : ℝ) : ℂ)) • S m k (v k)

theorem split (W : Finset Freq) (S : Kernel E) (σ : Freq → ℝ) (u v : Freq → E) :
    quadratic W u (applyK W S (filterMode σ v)) =
    quadratic W (filterMode σ u) (applyK W S v) + quadratic W u (defect W S σ v) := by
  classical
  have h (m : Freq) : applyK W S (filterMode σ v) m =
      (σ m : ℂ) • applyK W S v m + defect W S σ v m := by
    simp only [filterMode, applyK, defect, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← add_smul, Complex.ofReal_sub]
    congr 1
    ring
  unfold quadratic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [h, inner_add_right, filterMode, inner_smul_left, inner_smul_right]
  simp

/-- The cost of moving the cutoff across the symmetrizer is uniform in
both the Galerkin window and scale. The unfiltered main pairing remains
visible so its intermediate modes can be taken on successively larger windows. -/
theorem pairing_bound (W : Finset Freq) (P S : Kernel E) (u v : Freq → E)
    {C A N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hn : 1 ≤ N)
    (ds : ∀ m ∈ W, ∀ k ∈ W, ‖S m k‖ ≤ C*latticeWeight 4 (m-k))
    (dp : ∀ m ∈ W, ∀ k ∈ W, ‖P m k‖ ≤ A*weight k*latticeWeight 4 (m-k)) :
    let σ := fun k => profile (N⁻¹ • coord k)
    let w := FilteredGenerator.perform W P v
    let D := (4*C*(∑' d, latticeWeight 3 d))*(A*(∑' d, latticeWeight 3 d))
    quadratic W u (applyK W S (filterMode σ w)) ≤
      quadratic W (filterMode σ u) (applyK W S w) + D*(mass W u + mass W v)/2 := by
  dsimp only
  let σ := fun k => profile (N⁻¹ • coord k)
  let w := FilteredGenerator.perform W P v
  let D := (4*C*(∑' d, latticeWeight 3 d))*(A*(∑' d, latticeWeight 3 d))
  let f := defect W S σ w
  have sd : 0 ≤ ∑' d, latticeWeight 3 d := tsum_nonneg fun d => by unfold latticeWeight; positivity
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have bound : mass W f ≤ D^2*mass W v := by
    have h := FilteredGenerator.commutator_after_generator W W W P S v hc ha hn ds dp
    simpa only [f, w, σ, defect, mass, D, mul_pow, mul_assoc] using h
  let T := ∑ k ∈ W, ‖u k‖*‖f k‖
  have q : quadratic W u f ≤ T := Finset.sum_le_sum fun k _ =>
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
  have cs : T^2 ≤ mass W u * mass W f := Finset.sum_mul_sq_le_sq_mul_sq W _ _
  have nn (z : Freq → E) : 0 ≤ mass W z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ub := cs.trans (mul_le_mul_of_nonneg_left bound (nn u))
  have tq : 2*T ≤ D*(mass W u+mass W v) := by
    apply le_of_sq_le_sq _ (mul_nonneg hd (add_nonneg (nn u) (nn v)))
    nlinarith only [ub, sq_nonneg (D*(mass W u-mass W v))]
  rw [split]
  change _ + quadratic W u f ≤ _ + D*(mass W u + mass W v)/2
  linarith


theorem hermitian_pair [CompleteSpace E] (W : Finset Freq) (S : Kernel E)
    (herm : ∀ m ∈ W, ∀ k ∈ W, S m k = ContinuousLinearMap.adjoint (S k m)) (u v : Freq → E) :
    quadratic W u (applyK W S v) = quadratic W v (applyK W S u) := by
  classical
  simp only [quadratic, applyK, inner_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  rw [herm k hk m hm, ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) ((S m k) (u k)) (v m)

/-- Two-sided filtering changes the principal energy rate by at most a
zeroth-order term when compared on the same larger window. -/
theorem rate_bound [CompleteSpace E] (W : Finset Freq) (P S : Kernel E) (u : Freq → E)
    {C A N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hn : 1 ≤ N)
    (herm : ∀ m ∈ W, ∀ k ∈ W, S m k = ContinuousLinearMap.adjoint (S k m))
    (ds : ∀ m ∈ W, ∀ k ∈ W, ‖S m k‖ ≤ C*latticeWeight 4 (m-k))
    (dp : ∀ m ∈ W, ∀ k ∈ W, ‖P m k‖ ≤ A*weight k*latticeWeight 4 (m-k)) :
    let σ := fun k => profile (N⁻¹ • coord k)
    let v := filterMode σ u
    let w := FilteredGenerator.perform W P v
    let D := (4*C*(∑' d, latticeWeight 3 d))*(A*(∑' d, latticeWeight 3 d))
    spatialRate W S u (filterMode σ w) ≤ spatialRate W S v w + 2*D*mass W u := by
  let σ := fun k => profile (N⁻¹ • coord k)
  let v := filterMode σ u
  let w := FilteredGenerator.perform W P v
  let D := (4*C*(∑' d, latticeWeight 3 d))*(A*(∑' d, latticeWeight 3 d))
  have sd : 0 ≤ ∑' d, latticeWeight 3 d := tsum_nonneg fun d => by unfold latticeWeight; positivity
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have contraction : mass W v ≤ mass W u := by
    apply Finset.sum_le_sum
    intro k hk
    have r := profile_range (N⁻¹ • coord k)
    have rng : σ k ∈ Set.Icc (0:ℝ) 1 := r
    have nle : ‖v k‖ ≤ ‖u k‖ := by
      simp only [v, filterMode, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg rng.1]
      exact mul_le_of_le_one_left (norm_nonneg _) rng.2
    exact pow_le_pow_left₀ (norm_nonneg _) nle 2
  have bound := pairing_bound W P S u v hc ha hn ds dp
  change quadratic W u (applyK W S (filterMode σ w)) ≤
    quadratic W v (applyK W S w) + D*(mass W u+mass W v)/2 at bound
  change spatialRate W S u (filterMode σ w) ≤ spatialRate W S v w + 2*D*mass W u
  unfold spatialRate
  rw [hermitian_pair W S herm (filterMode σ w) u, hermitian_pair W S herm w v]
  linarith [mul_le_mul_of_nonneg_left contraction hd]

#print axioms hermitian_pair
#print axioms rate_bound
#print axioms split
#print axioms pairing_bound
end
end Schlafli.FilteredEnergyPair
