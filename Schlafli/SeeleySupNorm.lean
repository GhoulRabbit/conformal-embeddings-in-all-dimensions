import Schlafli.SeeleyFixedDomain

namespace Schlafli.SeeleyNewtonTorus
open Set Filter MeasureTheory SeeleyCube NewtonFourierTail NewtonTorusSmoothing
open scoped ENNReal ContDiff Topology
noncomputable section

def totalVolume (k : ℕ) : ℝ≥0∞ :=
  ∑ _i : Fin 3, ∑ _l ∈ Finset.range (k+1), (volume : Measure P) domain

theorem totalVolumeFinite (k : ℕ) : totalVolume k < ⊤ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => cubeCompact.measure_lt_top

theorem gradeSup (f : P → ℂ) (k : ℕ) {A : ℝ} (hA : 0≤A)
    (bd : ∀ i l, l≤k → ∀ x∈domain, ‖derivative f i l x‖ ≤ A) :
    physicalNorm f k ≤ Real.sqrt (totalVolume k).toReal * A := by
  have he : physicalGrade f k ≤ totalVolume k * (ENNReal.ofReal A)^2 := by
    unfold totalVolume physicalGrade; rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i _
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro l hl
    calc
      _ ≤ ∫⁻ _ : P in domain, (ENNReal.ofReal A)^2 := by
        apply lintegral_mono_ae; apply (ae_restrict_iff' cubeCompact.isClosed.measurableSet).mpr
        refine Eventually.of_forall fun x hx => ?_
        change ‖derivative f i l x‖ₑ ^2 ≤ (ENNReal.ofReal A)^2
        rw [← ofReal_norm_eq_enorm]; exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (bd i l (by
          have := Finset.mem_range.mp hl; omega) x hx)) _
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
  have r := ENNReal.toReal_mono (ENNReal.mul_lt_top (totalVolumeFinite k) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne he
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow, ENNReal.toReal_ofReal hA] at r
  simpa only [physicalNorm,Real.sqrt_mul ENNReal.toReal_nonneg,Real.sqrt_sq hA] using Real.sqrt_le_sqrt r

/-- Explicit derivative-order input: every scalar pure derivative of
orders 0..k is bounded by the same A on the exact solving cube. -/
theorem fixedDataSup (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ (v : ConcreteNewtonStage.Data) (i j : Fin 3)
    (A : ℝ), 0≤A → ContDiffOn ℝ ∞ (v i j) solveBall →
    (∀ d l, l≤k → ∀ x∈domain, ‖derivative (fun y => (v i j y : ℂ)) d l x‖ ≤ A) →
    normAt k (extendData v i j) ≤ C*A := by
  obtain ⟨K,hK,b⟩ := fixedDataNorm k
  refine ⟨K*Real.sqrt (totalVolume k).toReal,mul_nonneg hK (Real.sqrt_nonneg _),fun v i j A hA hs h => ?_⟩
  exact (b v i j hs).trans ((mul_le_mul_of_nonneg_left (gradeSup _ k hA h) hK).trans_eq (mul_assoc _ _ _).symm)

#print axioms fixedDataSup
end
end Schlafli.SeeleyNewtonTorus
