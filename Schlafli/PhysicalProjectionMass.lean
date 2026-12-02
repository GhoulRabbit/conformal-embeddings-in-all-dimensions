import Schlafli.TorusEvolutionEnergy

namespace Schlafli.PhysicalProjectionMass
open Set MeasureTheory UnitAddTorus PhysicalGalerkin TorusEvolutionEnergy
open FiniteHilbertEnergy GalerkinCoercivity CutoffCommutator
open scoped InnerProductSpace
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def physical (f : Comps → Field) :=
  ∑ i, ‖ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure Space) ℂ (f i)‖^2

private theorem invmode (m : Mode) : mode (pair m) = m := by ext i; fin_cases i <;> rfl
private theorem inj : Function.Injective pair := by
  intro a b h
  simpa only [invmode] using congrArg mode h

theorem parseval_restricted (f : Field) (W : Finset Mode) :
    ∑ k ∈ W, ‖coeff k f‖^2 ≤ ‖ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure Space) ℂ f‖^2 :=
  Orthonormal.sum_inner_products_le _ mFourierBasis.orthonormal

/-- The double-filtered physical forcing is a contraction from the full
Hilbert space; the right side has no Fourier window and no cutoff. -/
theorem source_contraction (W : Finset Mode) (σ : Mode → ℝ) (hσ : ∀ k ∈ W, |σ k| ≤ 1)
    (f : Comps → Field) : mass (positions W) (blocks (force (W:=W) σ f)) ≤ physical f := by
  classical
  unfold mass positions
  rw [Finset.sum_image inj.injOn]
  have block (k : Mode) (hk : k ∈ W) :
      ‖blocks (force (W:=W) σ f) (pair k)‖^2 = ∑ i, ‖(σ k : ℂ)*coeff k (f i)‖^2 := by
    simp only [blocks,invmode,dif_pos hk,PiLp.norm_sq_eq_of_L2]
    rfl
  calc
    _ = ∑ k ∈ W, ∑ i, ‖(σ k : ℂ)*coeff k (f i)‖^2 := Finset.sum_congr rfl block
    _ ≤ ∑ k ∈ W, ∑ i, ‖coeff k (f i)‖^2 := by
      apply Finset.sum_le_sum; intro k hk; apply Finset.sum_le_sum; intro i hi
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hσ k hk) (norm_nonneg _)).trans_eq (one_mul _)
    _ = ∑ i, ∑ k ∈ W, ‖coeff k (f i)‖^2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => parseval_restricted (f i) W

theorem initial_upper (W : Finset Freq) (K : Kernel Hilbert) (x : Freq → Hilbert)
    {M : ℝ} (hm : 0 ≤ M) (hk : mass W (applyK W K x) ≤ M^2*mass W x) :
    quadratic W x (applyK W K x) ≤ M*mass W x := by
  have h := cross W K x x hm hk
  linarith only [h]

#print axioms source_contraction
#print axioms initial_upper
end
end Schlafli.PhysicalProjectionMass