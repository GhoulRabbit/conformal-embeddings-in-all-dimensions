import Schlafli.DifferentiatedGalerkinSharpBounds
import Schlafli.SpatialJetFourier
import Schlafli.SmoothGalerkinLimitJetTime

namespace Schlafli.DifferentiatedGalerkinSobolevPoint
open Set MeasureTheory UnitAddTorus PhysicalGalerkin TorusEvolutionEnergy
open DifferentiatedGalerkinTame DifferentiatedGalerkinData DifferentiatedGalerkinSharpBounds
open SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitJets SmoothGalerkinLimitJetTime
open SpatialJetCalculus SpatialJetFourier PhysicalTimeMultipliers
noncomputable section

private theorem penalty (k : Mode) : ((1:ℝ)/rho k^2)^2≤decay k := by
  have r1 : 1≤rho k := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  change _≤1/growth k^3
  rw [div_pow,one_pow,←pow_mul]
  exact one_div_le_one_div_of_le (pow_pos (growth_pos _) _) ((pow_le_pow_left₀ (growth_pos _).le (growth_rho _) 3).trans
    (pow_le_pow_right₀ r1 (by decide : 3≤2*2)))

/-- Uniform C^r bounds from the genuine H^(r+2) norm on the 2-torus. The proof
uses Cauchy-Schwarz against the summable fourth power of the inverse lattice weight. -/
theorem embed (m : ℕ) (f : Field) (hf : Summable (smass (m+2) f)) :
    Summable (fun k => rho k^m*‖coeff k f‖) ∧
    (∑' k, rho k^m*‖coeff k f‖) ≤ Real.sqrt (DifferentiatedGalerkinData.radius*normSq (m+2) f) := by
  have rad : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  have rn (k) : 0<rho k := by unfold rho; positivity
  have eq (k : Mode) : (1/rho k^2)*(rho k^(m+2)*‖coeff k f‖)=rho k^m*‖coeff k f‖ := by
    rw [pow_add]; field_simp [(rn k).ne']; ring
  have each (s : Finset Mode) : ∑ k∈s, rho k^m*‖coeff k f‖ ≤ Real.sqrt (DifferentiatedGalerkinData.radius*normSq (m+2) f) := by
    apply Real.le_sqrt_of_sq_le
    have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => 1/rho k^2) (fun k => rho k^(m+2)*‖coeff k f‖)
    simp_rw [eq] at cs
    have small := (Finset.sum_le_sum fun k (_ : k∈s) => penalty k).trans
      (decaySummable.sum_le_tsum _ (fun k _ => FourierSchur.latticeWeight_nonneg _ (pair k)))
    exact cs.trans (mul_le_mul small (hf.sum_le_tsum s (fun k _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) rad)
  have sum := summable_of_sum_le (fun k => mul_nonneg (pow_nonneg (rn k).le _) (norm_nonneg _)) each
  exact ⟨sum,le_of_tendsto' sum.hasSum each⟩

theorem pointwise {a b : ℝ} (ab : a≤b) (U : Family a b) (h : Tower U) (s : Word)
    (t : ℝ) (ht : t∈Icc a b) (x : Space) (hU : Summable (smass (s.length+2) (slice ab (U []) t))) :
    ‖slice ab (U s) t x‖ ≤ (2*Real.pi)^s.length*
      Real.sqrt (DifferentiatedGalerkinData.radius*normSq (s.length+2) (slice ab (U []) t)) := by
  let F := slice ab (U []) t
  let C := (2*Real.pi)^s.length
  have cn : 0≤C := by dsimp [C]; positivity
  have spec := embed s.length F hU
  have r (k) : ‖term (symbol s) k F‖ ≤ C*(rho k^s.length*‖coeff k F‖) := by
    have hs (z : ℂ) (v : Field) : ‖z • v‖=‖z‖*‖v‖ := norm_smul z v
    rw [term,hs,norm_mul,mFourier_norm,mul_one,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have sy (w : Word) : ‖symbol w k‖≤(2*Real.pi)^w.length*growth k^w.length := by
      induction w with
      | nil => simp [symbol]
      | cons d w ih =>
        rw [symbol,norm_mul,List.length_cons,pow_succ,pow_succ]
        exact (mul_le_mul (SmoothGalerkinLimitTrials.multi_bound k d) ih (norm_nonneg _)
          (mul_nonneg (by positivity) (growth_pos _).le)).trans_eq (by ring)
    exact (sy s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (growth_pos k).le (growth_rho k) s.length) cn)
  have sr := spec.1.mul_left C
  have sm := sr.of_nonneg_of_le (fun k => norm_nonneg _) r
  rw [←word_field ab U h s t ht]
  refine ((applySymbol (symbol s) F).norm_coe_le_norm x).trans ((norm_tsum_le_tsum_norm sm).trans ?_)
  exact (sm.tsum_le_tsum r sr).trans ((tsum_mul_left).trans_le (mul_le_mul_of_nonneg_left spec.2 cn))

#print axioms pointwise
end
end Schlafli.DifferentiatedGalerkinSobolevPoint
