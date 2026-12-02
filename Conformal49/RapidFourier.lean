import Conformal49.FrequencyGrid
import Conformal49.PeriodicJets

/-! Uniform rapid decay in the actual radial frequency, and Fourier
inversion for every smooth periodic function. -/
namespace Conformal49.RapidFourier
open Set Filter TorusFourier FrequencyGrid PeriodicJets
open scoped BigOperators Topology ContDiff
noncomputable section

private theorem multiplier_norm (i : Fin 4) (k : Mode) :
    ‖freq i k‖ = ‖angular k i‖ := by
  simp [freq,angular,vec,norm_mul,Real.norm_eq_abs,abs_mul,Real.pi_pos.le]

theorem bound_by_tower (f : Field) (v : Fin 4 → ℕ → Field) (base : ∀ i, v i 0 = f)
    (dv : ∀ i j, AxisDeriv (v i j) (v i (j+1)) i) (s : ℕ) :
    ∀ k : Mode, ‖coeff f k‖ * (radius k)^s ≤ ‖f‖ + ∑ i, ‖v i s‖ := by
  intro k
  by_cases small : ‖angular k‖ ≤ 1
  · rw [radius,max_eq_left small,one_pow,mul_one]
    exact (coeff_sup f k).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  · obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => ‖angular k i‖) Finset.univ_nonempty
    have eqn : ‖angular k‖ = ‖angular k i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _))) (norm_le_pi_norm _ _)
    have d := congrArg norm (iterated_coeff i (v i) (dv i) s k)
    simp only [base,norm_mul,norm_pow,multiplier_norm] at d
    rw [radius,max_eq_right (le_of_not_ge small),eqn,mul_comm,← d]
    exact (coeff_sup _ _).trans ((Finset.single_le_sum (f := fun j => ‖v j s‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem coefficient_bound (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) (s : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Mode, ‖coeff f k‖ * (radius k)^s ≤ M := by
  obtain ⟨v,base,dv⟩ := derivative_tower f hf
  exact ⟨_,add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),bound_by_tower f v base dv s⟩

theorem rapid (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) :
    ∀ s : ℕ, Summable (fun k => ‖coeff f k‖ * (radius k)^s) := by
  intro s
  obtain ⟨M,_,cap⟩ := coefficient_bound f hf (s+8)
  apply (inverse_summable.mul_left M).of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (radius_pos k).le _))
  intro k
  rw [mul_one_div,le_div_iff₀ (pow_pos (radius_pos _) _),mul_assoc,← pow_add]
  exact cap k

theorem inversion (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) (x : X) :
    HasSum (fun k => coeff f k * UnitAddTorus.mFourier k (descend x)) (f (descend x)) := by
  have h : Summable (fun k => ‖coeff f k‖) := by simpa using rapid f hf 0
  exact UnitAddTorus.hasSum_mFourier_series_apply_of_summable h.of_norm (descend x)

end
end Conformal49.RapidFourier
