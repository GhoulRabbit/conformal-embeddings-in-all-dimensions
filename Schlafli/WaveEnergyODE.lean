import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Schlafli.WaveEnergyODE
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def energy (S : Op E) (v : E) : ℝ := ⟪v, S v⟫
def principal (S L : Op E) : Op E := S.comp L + (ContinuousLinearMap.adjoint L).comp S
def rate (D S L : Op E) (v f : E) : ℝ :=
  energy D v + energy (principal S L) v + ⟪v, S f⟫ + ⟪f, S v⟫

/-- The derivative is taken along the given mode equation on a closed interval.
The whole operator L occurs only through the symmetrized energy production. -/
theorem balance {J : Set ℝ} {t : ℝ} {S : ℝ → Op E} {D L : Op E} {f : E}
    {u : ℝ → E} (ds : HasDerivWithinAt S D J t)
    (du : HasDerivWithinAt u (L (u t) + f) J t) :
    HasDerivWithinAt (fun s => energy (S s) (u s)) (rate D (S t) L (u t) f) J t := by
  have h := du.inner ℝ (ds.clm_apply du)
  convert h using 1
  simp only [rate, energy, principal, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    map_add, inner_add_right, inner_add_left, ContinuousLinearMap.adjoint_inner_right]
  ring

omit [CompleteSpace E] in
private theorem bracket_le (A : Op E) (v w : E) :
    ⟪v, A w⟫ ≤ ‖A‖*(‖v‖*‖w‖) := by
  calc
    _ ≤ ‖v‖*‖A w‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖*(‖A‖*‖w‖) := mul_le_mul_of_nonneg_left (A.le_opNorm w) (norm_nonneg _)
    _ = _ := by ring

theorem rate_bound (D S L : Op E) (v f : E) {B M H : ℝ}
    (d : ‖D‖ ≤ B) (s : ‖S‖ ≤ M) (p : ‖principal S L‖ ≤ H) :
    rate D S L v f ≤ (B+H+M)*‖v‖^2 + M*‖f‖^2 := by
  have bnd (A : Op E) (x y : E) (C : ℝ) (h : ‖A‖ ≤ C) :
      ⟪x,A y⟫ ≤ C*(‖x‖*‖y‖) :=
    (bracket_le A x y).trans (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  unfold rate energy
  have hm := (norm_nonneg S).trans s
  nlinarith only [bnd D v v B d, bnd (principal S L) v v H p, bnd S v f M s, bnd S f v M s,
    mul_nonneg hm (sq_nonneg (‖v‖-‖f‖))]

/-- An integrating-factor estimate with the actual squared L²-in-time forcing.
It needs no bound for the full generator norm, which can diverge with the cutoff. -/
theorem uniform_energy (a b : ℝ) (S D L : ℝ → Op E) (u f : ℝ → E)
    {c B H M : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (coercive : ∀ r ∈ Icc a b, ∀ v, c*‖v‖^2 ≤ energy (S r) v)
    (hS : ∀ r ∈ Icc a b, ‖S r‖ ≤ M) (hD : ∀ r ∈ Icc a b, ‖D r‖ ≤ B)
    (hP : ∀ r ∈ Icc a b, ‖principal (S r) (L r)‖ ≤ H)
    (ds : ∀ r ∈ Icc a b, HasDerivWithinAt S (D r) (Icc a b) r)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (L r (u r)+f r) (Icc a b) r)
    (hf : ContinuousOn f (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
    let K := (B+H+M)/c
    c*‖u t‖^2 ≤ Real.exp (K*(t-a)) * energy (S a) (u a) +
      ∫ r in a..t, Real.exp (K*(t-r))*(M*‖f r‖^2) := by
  let K := (B+H+M)/c
  let w (r : ℝ) := Real.exp (K*(t-r))
  let e (r : ℝ) := energy (S r) (u r)
  let d (r : ℝ) := rate (D r) (S r) (L r) (u r) (f r)
  have hK : 0 ≤ K := div_nonneg (by linarith) hc.le
  have he (r) (hr : r ∈ Icc a b) : HasDerivWithinAt e (d r) (Icc a b) r :=
    balance (ds r hr) (du r hr)
  have dw (r : ℝ) : HasDerivAt w (-K*w r) r := by
    simpa [w, mul_comm, mul_assoc] using
      (((hasDerivAt_id r).const_sub t).const_mul K).exp
  have dwE (r) (hr : r ∈ Icc a b) :=
    (dw r).hasDerivWithinAt.mul (he r hr)
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have bound (r) (hr : r ∈ Icc a b) : d r ≤ K*e r+M*‖f r‖^2 := by
    calc d r ≤ (B+H+M)*‖u r‖^2+M*‖f r‖^2 := rate_bound _ _ _ _ _ (hD r hr) (hS r hr) (hP r hr)
         _ = K*(c*‖u r‖^2)+M*‖f r‖^2 := by dsimp [K]; field_simp; ring
         _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (coercive r hr _) hK) _
  have hw : ContinuousOn w (Icc a t) := fun r _ => (dw r).continuousAt.continuousWithinAt
  have hwf : ContinuousOn (fun r => w r*(M*‖f r‖^2)) (Icc a t) :=
    hw.mul
      (continuousOn_const.mul ((hf.mono sub).norm.pow 2))
  have result := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    (g:=fun r => w r*e r) (g':=fun r => -K*w r*e r + w r*d r) ht.1
    (fun r hr => (dwE r (sub hr)).continuousWithinAt.mono sub)
    (fun r hr => (dwE r (sub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hr.1,hr.2.trans_le ht.2⟩))
    (hwf.integrableOn_compact isCompact_Icc) (fun r hr => by
      have := mul_le_mul_of_nonneg_left (bound r (sub (Ico_subset_Icc_self hr))) (Real.exp_pos (K*(t-r))).le
      change w r*d r ≤ w r*(K*e r+M*‖f r‖^2) at this
      change -K*w r*e r + w r*d r ≤ w r*(M*‖f r‖^2)
      nlinarith only [this])
  have wt : w t = 1 := by simp [w]
  change w t*e t - w a*e a ≤ _ at result
  rw [wt,one_mul] at result
  change c*‖u t‖^2 ≤ w a*e a + ∫ r in a..t, w r*(M*‖f r‖^2)
  exact (coercive t ht (u t)).trans (by linarith only [result] : e t ≤ _)

#print axioms balance
#print axioms uniform_energy

/-- Zero-initial-data bound with a single constant for every time. In
particular it remains uniform in an independent Fourier cutoff whenever
the four coefficient bounds have been obtained uniformly. -/
theorem zero_forced (a b : ℝ) (S D L : ℝ → Op E) (u f : ℝ → E)
    {c B H M : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (coercive : ∀ r ∈ Icc a b, ∀ v, c*‖v‖^2 ≤ energy (S r) v)
    (hS : ∀ r ∈ Icc a b, ‖S r‖ ≤ M) (hD : ∀ r ∈ Icc a b, ‖D r‖ ≤ B)
    (hP : ∀ r ∈ Icc a b, ‖principal (S r) (L r)‖ ≤ H)
    (ds : ∀ r ∈ Icc a b, HasDerivWithinAt S (D r) (Icc a b) r)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (L r (u r)+f r) (Icc a b) r)
    (hf : ContinuousOn f (Icc a b)) (u₀ : u a=0) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖u t‖^2 ≤ (Real.exp (((B+H+M)/c)*(b-a))*M/c) * ∫ r in a..b, ‖f r‖^2 := by
  let K := (B+H+M)/c
  let Q := Real.exp (K*(b-a))*M
  have hK : 0 ≤ K := div_nonneg (by linarith) hc.le
  have hQ : 0 ≤ Q := mul_nonneg (Real.exp_pos _).le hM
  have h := uniform_energy a b S D L u f hc hB hH hM coercive hS hD hP ds du hf t ht
  simp only [energy, u₀, map_zero, inner_zero_right, mul_zero, zero_add] at h
  have hsq : ContinuousOn (fun r => ‖f r‖^2) (Icc a b) := hf.norm.pow 2
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have cont : Continuous (fun r : ℝ => Real.exp (K*(t-r))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have cr : ContinuousOn (fun r => Real.exp (K*(t-r))*(M*‖f r‖^2)) (Icc a t) :=
    cont.continuousOn.mul (continuousOn_const.mul (hsq.mono sub))
  have cg : ContinuousOn (fun r => Q*‖f r‖^2) (Icc a t) :=
    continuousOn_const.mul (hsq.mono sub)
  have h₁ := cr.intervalIntegrable_of_Icc (μ:=volume) ht.1
  have h₂ := cg.intervalIntegrable_of_Icc (μ:=volume) ht.1
  have step := intervalIntegral.integral_mono_on ht.1 h₁ h₂ (fun r hr => by
    have m := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show t-r ≤ b-a by linarith [hr.1,ht.2]) hK)
    change Real.exp (K*(t-r))*(M*‖f r‖^2) ≤ Q*‖f r‖^2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m hM) (sq_nonneg _))
  have total := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖f r‖))
    (hsq.intervalIntegrable_of_Icc (μ:=volume) (ht.1.trans ht.2))
  rw [intervalIntegral.integral_const_mul] at step
  have all := (h.trans step).trans (mul_le_mul_of_nonneg_left total hQ)
  change ‖u t‖^2 ≤ Q/c * ∫ r in a..b, ‖f r‖^2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
  exact all

#print axioms zero_forced
end
end Schlafli.WaveEnergyODE
