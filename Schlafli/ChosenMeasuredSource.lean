import Schlafli.PhysicalNewtonResidualExtension
import Schlafli.NewtonSourceProducts

namespace Schlafli.ChosenMeasuredSource
open Set ParameterVariation ConcreteNewtonStage NewtonTorusSmoothing NewtonFourierTail
open PhysicalNewtonResidual SeeleyNewtonTorus NewtonPointwise NewtonPhysicalBounds
open NewtonSourceProducts SeedFourierBallInverse
open scoped ContDiff
noncomputable section

theorem monotone_norm (f : Field) (hf : ∀ k, Summable (mass k (coeff f))) {j k : ℕ} (jk : j≤k) :
    normAt j f≤normAt k f := by
  apply Real.sqrt_le_sqrt
  apply Summable.tsum_le_tsum _ (hf j) (hf k)
  intro z
  have one : 1≤weight z := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (weight_nonneg z) _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one jk) (norm_nonneg _)) 2

/-- Six Sobolev derivatives of the nine extended residual fields pay for
three full physical derivatives including the untruncated high modes. -/
theorem residual_six {I : Type*} (d : I→Data)
    (regular : ∀ n i j, ContDiffOn ℝ ∞ (d n i j) solveBall)
    (D : Set T) (i j : Fin 3) :
    Bounds (fun _ : I => (1:ℝ)) (fun n => errorNorm 6 (d n)) D 3
      (fun n x => residual (d n) x i j) := by
  have reg n := source_energy (d n) (r:=1/100) (by norm_num) (regular n) i j
  refine ⟨fun n => (NewtonFullField.real_smooth _ (reg n)).contDiffOn,fun l hl => ?_⟩
  let C := ‖omega‖^l * embeddingConstant
  have cn : 0≤C := mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.sqrt_nonneg _)
  refine ⟨C,cn,fun n x _ => ?_⟩
  have b := NewtonFullField.real_bound _ (reg n) l x
  have le := (monotone_norm _ (reg n) (show l+3≤6 by omega)).trans (errorNorm_entry 6 (d n) i j)
  rw [← mul_assoc] at b
  simpa using b.trans (mul_le_mul_of_nonneg_left le cn)

#print axioms residual_six
end
end Schlafli.ChosenMeasuredSource
