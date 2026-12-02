import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The base of the prescribed-jet construction in Long, Theorem 3.1.
We integrate a real analytic germ by its convergent power series, then
choose its tangent and normal velocities to give the specified second jet. -/
namespace Conformal49.LongCurve
noncomputable section
open Filter
open scoped Topology ENNReal

private def integratedCoeff (p : FormalMultilinearSeries ℝ ℝ ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => p.coeff n / ((n : ℝ) + 1)

private abbrev integralSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) :=
  FormalMultilinearSeries.ofScalars ℝ (integratedCoeff p)

private theorem integral_radius {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : 0 < p.radius) :
    0 < (integralSeries p).radius := by
  obtain ⟨r, hr, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C, hC, bound⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  apply hr.trans_le
  apply (integralSeries p).le_radius_of_bound (C * (r : ℝ))
  intro n
  cases n with
  | zero =>
    simp [FormalMultilinearSeries.norm_apply_eq_norm_coef, integralSeries, integratedCoeff]
    positivity
  | succ n =>
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
        integratedCoeff, norm_div, pow_succ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ r.coe_nonneg
    apply le_trans _ (bound n)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.coe_nonneg n)
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    apply div_le_self (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- An analytic primitive on an actual neighborhood of zero, with chosen
constant term zero. No ODE existence hypothesis is used. -/
theorem primitive {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (f t) t := by
  obtain ⟨p, r, hp⟩ := hf
  let q := integralSeries p
  have hq := q.hasFPowerSeriesOnBall (integral_radius (hp.r_pos.trans_le hp.r_le))
  refine ⟨q.sum, hq.analyticAt, ?_, ?_⟩
  · simpa [q, FormalMultilinearSeries.coeff, integralSeries, integratedCoeff,
      FormalMultilinearSeries.ofScalars] using (hq.coeff_zero (fun _ => 1)).symm
  · filter_upwards [hp.eventually_hasSum, hq.fderiv.eventually_hasSum,
        hq.analyticAt.eventually_analyticAt] with t H D ht
    have D' := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum D
    have term (n : ℕ) :
        (q.derivSeries n (fun _ => t)) 1 = p n (fun _ => t) := by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
          FormalMultilinearSeries.apply_eq_pow_smul_coeff, ContinuousLinearMap.smul_apply,
          FormalMultilinearSeries.derivSeries_coeff_one]
      simp [q,integralSeries,integratedCoeff,nsmul_eq_mul, mul_div_cancel₀,
        show (n : ℝ) + 1 ≠ 0 by positivity]
    have D'' : HasSum (fun n => p n (fun _ => t)) (deriv q.sum t) := by
      simpa only [ContinuousLinearMap.apply_apply, zero_add, deriv, term] using D'
    have eq : deriv q.sum t = f t := D''.unique (by simpa only [zero_add] using H)
    exact eq ▸ ht.differentiableAt.hasDerivAt

variable {m : ℕ}
abbrev V (m : ℕ) := ℝ × (Fin m → ℝ)

def speedSq (v : V m) : ℝ := v.1 ^ 2 + ∑ i, v.2 i ^ 2

/-- For every normalized analytic one-dimensional metric and every prescribed
normal acceleration B there is an actual analytic curve germ. Its squared
speed equals the metric throughout a neighborhood, and its first two
derivatives and position at zero are specified. -/
theorem prescribed_curve (g : ℝ → ℝ) (B : Fin m → ℝ) (hg : AnalyticAt ℝ g 0)
    (g0 : g 0 = 1) (g1 : HasDerivAt g 0 0) :
    ∃ F : ℝ → V m, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
      HasDerivAt F (1,0) 0 ∧ HasDerivAt (deriv F) (0,B) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), speedSq (deriv F t) = g t := by
  let b := ∑ i, B i ^ 2
  let d := fun t : ℝ => 1+t^2*b
  let k := fun t : ℝ => Real.sqrt (g t / d t)
  have d0 : d 0 = 1 := by simp [d]
  have d1 : HasDerivAt d 0 0 := by
    simpa [d] using (((hasDerivAt_id (0:ℝ)).pow 2).mul_const b).const_add 1
  have da : AnalyticAt ℝ d 0 :=
    analyticAt_const.add (((analyticAt_id.pow 2).mul analyticAt_const))
  have ratio0 : g 0 / d 0 = 1 := by rw [g0,d0]; norm_num
  have ha : AnalyticAt ℝ k 0 :=
    (Real.contDiffAt_sqrt (by rw [ratio0]; norm_num)).analyticAt.comp
      (hg.div da (by rw [d0]; norm_num))
  have k0 : k 0 = 1 := by simp [k,ratio0]
  have k1 : HasDerivAt k 0 0 := by
    simpa [k] using ((g1.div d1 (by rw [d0]; norm_num)).sqrt (by rw [ratio0]; norm_num))
  obtain ⟨u, hu, u0, du⟩ := primitive ha
  obtain ⟨v, hv, v0, dv⟩ := primitive (analyticAt_id.mul ha)
  let F := fun t : ℝ => (u t, fun i : Fin m => v t * B i)
  let W := fun t : ℝ => (k t, fun i : Fin m => (t*k t) * B i)
  have derivF : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (W t) t := by
    filter_upwards [du,dv] with t ht hs
    exact ht.prodMk (hasDerivAt_pi.mpr (fun i => hs.mul_const (B i)))
  have zeroW : W 0 = (1,0) := by simp [W,k0]; rfl
  have dW : HasDerivAt W (0,B) 0 := by
    apply k1.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    simpa [k0] using ((hasDerivAt_id (0:ℝ)).mul k1).mul_const (B i)
  have derivative_eq : deriv F =ᶠ[𝓝 0] W := derivF.mono fun t h => h.deriv
  refine ⟨F,hu.prod (analyticAt_pi_iff.mpr (fun i => hv.mul analyticAt_const)),
    by simp [F,u0,v0]; rfl, zeroW ▸ derivF.self_of_nhds, dW.congr_of_eventuallyEq derivative_eq, ?_⟩
  have pos := ((hg.div da (by rw [d0]; norm_num)).continuousAt).eventually
    (lt_mem_nhds (show 0 < g 0 / d 0 by rw [ratio0]; norm_num))
  filter_upwards [derivative_eq,pos] with t ht hp
  have hd : 0 < d t := by dsimp [d,b]; positivity
  have hsq : k t ^ 2 = g t / d t := Real.sq_sqrt hp.le
  rw [ht]
  calc
    speedSq (W t) = k t ^ 2 * d t := by
      simp only [speedSq,W,d,b,mul_pow,← Finset.mul_sum]
      ring
    _ = g t := by rw [hsq,div_mul_cancel₀ _ hd.ne']

end
end Conformal49.LongCurve
