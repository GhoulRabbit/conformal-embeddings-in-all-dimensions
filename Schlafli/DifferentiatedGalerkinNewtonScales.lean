import Schlafli.DifferentiatedGalerkinNewtonGuard
import Schlafli.NewtonResidualScale
import Schlafli.SeedFourierBallInverse

namespace Schlafli.DifferentiatedGalerkinNewtonScales
open Set NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail NewtonPointwise
open FourierSeedTube NewtonSourceProducts NewtonStageCoefficientGrowth
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 850000

def amplitude {I : Type*} (T e : I→ℝ) (p : ℕ) (i : I) := e i+1/(T i)^p

theorem positive {I : Type*} {T e : I→ℝ} (ht : ∀ i,1≤T i) (he : ∀ i,0≤e i) (p : ℕ) (i : I) :
    0≤amplitude T e p i := add_nonneg (he i) (div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans (ht i)) _))

/-- The variable in the PDE is the real part of the fully extended (untruncated)
Fourier residual. Measure that same field at the current cutoff, while its
coarse growth is only required at the preceding cutoff. -/
theorem current {I : Type*} (T prev e : I→ℝ) (F : I→Field) (loss : ℕ) (ht : ∀ i,1≤T i)
    (hp : ∀ i,1≤prev i) (next : ∀ i,(T i)^2=(prev i)^3)
    (reg : ∀ i j, Summable (mass j (coeff (F i))))
    (coarse : ∀ k, ∃ A : ℝ, 0 ≤ A ∧ ∀ i, normAt (3+k) (F i) ≤ A*(prev i)^(k+loss))
    (measure : ∀ i,normAt 3 (F i)≤e i)
    (D : Set NewtonPhysicalBounds.P) (m k : ℕ) :
    Bounds T (amplitude T e m) D k (fun i => NewtonFullField.liftedReal (F i)) := by
  refine ⟨fun i => (NewtonFullField.real_smooth _ (reg i)).contDiffOn,fun j _ => ?_⟩
  obtain ⟨C,cn,bd⟩ := NewtonResidualScale.actual T prev F loss ht hp next reg coarse m j
  refine ⟨C,cn,fun i x _ => ?_⟩
  have hc : ‖Complex.reCLM‖≤1 := LinearMap.mkContinuous_norm_le _ zero_le_one _ 
  rw [NewtonFullField.liftedReal,Complex.reCLM.iteratedFDeriv_comp_left (NewtonFullField.smooth _ (reg i)).contDiffAt
    (WithTop.coe_le_coe.mpr le_top)]
  apply (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
  apply ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)).trans
  apply (bd i x).trans
  rw [mul_assoc,amplitude]
  have tn := zero_le_one.trans (ht i)
  apply mul_le_mul_of_nonneg_left _ cn
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (measure i) (pow_nonneg tn _))
    (le_mul_of_one_le_left (div_nonneg zero_le_one (pow_nonneg tn _)) (one_le_pow₀ (ht i)))

/-- The identical real residual at the previous scale, prior to any use of its
small measured norm. The finite additive high-order loss is an amplitude. -/
theorem previous {I : Type*} (prev : I→ℝ) (F : I→Field) (loss : ℕ) (hp : ∀ i,1≤prev i)
    (reg : ∀ i j, Summable (mass j (coeff (F i))))
    (coarse : ∀ k, ∃ A : ℝ, 0≤A ∧ ∀ i,normAt (3+k) (F i)≤A*(prev i)^(k+loss))
    (D : Set NewtonPhysicalBounds.P) (k : ℕ) :
    Bounds prev (fun i => (prev i)^loss) D k (fun i => NewtonFullField.liftedReal (F i)) := by
  refine ⟨fun i => (NewtonFullField.real_smooth _ (reg i)).contDiffOn,fun j _ => ?_⟩
  obtain ⟨C,cn,bd⟩ := coarse j
  have en : 0≤embeddingConstant := Real.sqrt_nonneg _
  refine ⟨‖omega‖^j*embeddingConstant*C, mul_nonneg (mul_nonneg (by positivity) en) cn,fun i x _ => ?_⟩
  have est := NewtonFullField.real_bound (F i) (reg i) j x
  rw [Nat.add_comm j 3] at est
  apply est.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bd i) en) (pow_nonneg (norm_nonneg _) _)).trans_eq _)
  rw [pow_add];ring

/-- Geometric inputs can be reevaluated at the larger current cutoff even
when their polynomial constants were established using only the earlier one. -/
theorem earlier_le {I : Type*} {T prev : I→ℝ} (ht : ∀ i,1≤T i) (hp : ∀ i,1≤prev i)
    (next : ∀ i,(T i)^2=(prev i)^3) (i : I) : prev i≤T i := by
  by_contra! contra
  have a := pow_lt_pow_left₀ contra (zero_le_one.trans (ht i)) (by decide : (2:ℕ)≠0)
  have b := pow_le_pow_right₀ (hp i) (by decide : (2:ℕ)≤3)
  linarith only [next i,a,b]

#print axioms current
#print axioms previous
end
end Schlafli.DifferentiatedGalerkinNewtonScales
