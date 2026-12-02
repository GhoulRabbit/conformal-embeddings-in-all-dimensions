import Schlafli.ConcreteNewtonStage

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds
open scoped BigOperators NNReal
noncomputable section

def spectralBound (t : ℝ) (v : Raw) (b : ℝ) : Prop :=
  (∀ i, normAt 0 (smooth t (v.1 i)) ≤ b) ∧
  (∀ i, normAt 0 (smooth t (v.2.1 i)) ≤ b) ∧ normAt 0 (smooth t v.2.2) ≤ b

def jetConstant : ℝ := 125*(1+‖omega‖)

theorem physical_jet (t : ℝ) (ht : 1 ≤ t) (v : Raw) (x : Vec) {b : ℝ} (hb : 0 ≤ b)
    (h : spectralBound t v b) :
    ‖fderiv ℝ (update t v).1 x‖ ≤ jetConstant*t^4*b ∧
    |(update t v).2.2 x| ≤ jetConstant*t^4*b := by
  have ht0 : 0 ≤ t := by linarith
  have sj : 0 ≤ jetConstant := by unfold jetConstant; positivity
  have sc : 125*‖omega‖ ≤ jetConstant := by unfold jetConstant; linarith
  constructor
  · change ‖fderiv ℝ (fun x i => realLift t (v.1 i) x) x‖ ≤ _
    have sm (i : Fin 3) : ContDiff ℝ (1:WithTop ℕ∞) (realLift t (v.1 i)) :=
      Complex.reCLM.contDiff.comp (lift_smooth _ _)
    rw [fderiv_pi fun i => (sm i).differentiable le_rfl x]
    apply ContinuousLinearMap.norm_pi_le_of_le _ (by positivity)
    intro i
    have hh := norm_iteratedFDerivWithin_one (𝕜:=ℝ) (realLift t (v.1 i)) (uniqueDiffWithinAt_univ (x:=x))
    rw [iteratedFDerivWithin_univ,fderivWithin_univ] at hh
    rw [← hh]
    have a := real_bernstein 1 t ht (v.1 i) x
    rw [pow_one] at a
    exact a.trans ((mul_le_mul_of_nonneg_left (h.1 i) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sc (by positivity)) hb))
  · have a := real_bernstein 0 t ht v.2.2 x
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] at a
    have hs : 125 ≤ jetConstant := by unfold jetConstant; linarith [norm_nonneg omega]
    exact a.trans ((mul_le_mul_of_nonneg_left h.2.2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hs (pow_le_pow_right₀ ht (by decide : 3 ≤ 4))
        (by positivity) sj) hb))

/-- The finite estimates imply the sharp unit coefficient at exponent 16,
including at every guarded state. This makes the margin test explicit. -/
theorem bootstrap16 {θ e : ℕ → ℝ} (R : FiniteToSmooth.FiniteEstimates θ e) (n : ℕ) :
    1 ≤ θ n ∧ e n ≤ 1/(θ n)^16 := by
  have next (k : ℕ) (x : 4 ≤ θ k) : 2*θ k ≤ θ (k+1) ∧ θ (k+1)^2=θ k^3 := by
    have pos : 0 < θ k := by linarith
    have exp : θ (k+1)=θ k*Real.sqrt (θ k) := by
      rw [R.scaleStep,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add pos,
        Real.rpow_one,← Real.sqrt_eq_rpow]
    have sqrt : 2 ≤ Real.sqrt (θ k) := by nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg (θ k)]
    rw [exp]
    exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left sqrt pos.le,
      by rw [mul_pow,Real.sq_sqrt pos.le]; ring⟩
  have base (k : ℕ) : θ 0 ≤ θ k := by
    induction k with
    | zero => rfl
    | succ k ih => linarith [(next k (R.scale0.trans ih)).1,R.scale0]
  have ht (k : ℕ) : 1 ≤ θ k := by linarith [R.scale0, base k]
  have init := NewtonGain.guarded_startup ht (fun k => (next k (R.scale0.trans (base k))).2)
    (fun k => (next k (R.scale0.trans (base k))).1) R.nonneg R.C_nonneg R.H_nonneg R.radius
    R.initial R.guard0 (fun k => R.startupSize.trans (pow_le_pow_left₀ (by linarith [R.scale0]) (base k) 4))
    R.displacement R.step
  exact ⟨ht n,(le_div_iff₀ (pow_pos (by linarith [ht n]) _)).mpr (init n).1⟩

def jetBudget (T A D : ℝ) := jetConstant*(A+D)*(4*(T⁻¹^10))

/-- The accumulated scalar displacement and tangential derivative displacement
both obey the same computable budget. It depends on the order-14 tail constant,
the right inverse low constant, and the initial cutoff. -/
theorem margins {θ e : ℕ → ℝ} (R : FiniteToSmooth.FiniteEstimates θ e) (raw : ℕ → Raw)
    (seed : State) (hseed : ContDiff ℝ NewtonRealization.Smooth seed.1)
    {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (sizes : ∀ n, R.guard n < R.ρ → spectralBound (θ n) (raw n) (A*(θ n)^2*e n+D/(θ n)^14))
    {s B : ℝ} (hs : 0 ≤ s) (small : s*(B+jetBudget (θ 0) A D) ≤ 1/2)
    (x : Vec) (seedBound : ‖fderiv ℝ seed.1 x‖ ≤ B ∧ |seed.2.2 x| ≤ B) (n : ℕ) :
    ‖s • fderiv ℝ (stage seed.1 (fun k => (update (θ k) (raw k)).1) n) x‖ ≤ 1/2 ∧
    1/2 ≤ 1+s*stage seed.2.2 (fun k => (update (θ k) (raw k)).2.2) n x := by
  let J := jetConstant*(A+D)
  have hJ : 0 ≤ J := by dsimp [J,jetConstant]; positivity
  have hj (k : ℕ) :
      ‖fderiv ℝ (update (θ k) (raw k)).1 x‖ ≤ J*((θ k)⁻¹^10) ∧
      |(update (θ k) (raw k)).2.2 x| ≤ J*((θ k)⁻¹^10) := by
    obtain ⟨ht,he⟩ := bootstrap16 R k
    have positive : 0 < θ k := by linarith
    have m := physical_jet (θ k) ht (raw k) x (b:= A*θ k^2*e k+D/θ k^14)
      (by have := R.nonneg k; positivity) (sizes k ((FiniteToSmooth.guard_and_decay R).1 k))
    have sub : jetConstant*θ k^4*(A*θ k^2*e k+D/θ k^14) ≤ J*((θ k)⁻¹^10) := by
      calc
        _ ≤ jetConstant*θ k^4*(A*θ k^2*(1/θ k^16)+D/θ k^14) := by
          exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left he
            (by positivity)) _) (by dsimp [jetConstant]; positivity)
        _ = _ := by dsimp [J]; field_simp [positive.ne']; ring
    exact ⟨m.1.trans sub,m.2.trans sub⟩
  have series := displacement_budget θ (show 2 ≤ θ 0 by linarith [R.scale0]) R.scaleStep 9
  have finite : ∑ k ∈ Finset.range n, J*((θ k)⁻¹^10) ≤ jetBudget (θ 0) A D := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((series.1.sum_le_tsum _ (fun k _ => by have := (bootstrap16 R k).1; positivity)).trans series.2) hJ
  have du (k : ℕ) : Differentiable ℝ (update (θ k) (raw k)).1 := by
    apply (contDiff_pi.mpr (fun i => (Complex.reCLM.contDiff.comp
      (lift_smooth (θ k) ((raw k).1 i) (n:=(1:WithTop ℕ∞)))))).differentiable le_rfl
  have dsum : DifferentiableAt ℝ (fun y => ∑ k ∈ Finset.range n, (update (θ k) (raw k)).1 y) x :=
    DifferentiableAt.sum fun k _ => du k x
  have deriv : ‖fderiv ℝ (stage seed.1 (fun k => (update (θ k) (raw k)).1) n) x‖ ≤ B+jetBudget (θ 0) A D := by
    unfold stage
    rw [fderiv_add (hseed.differentiable (by simp [NewtonRealization.Smooth]) x) dsum,
      fderiv_sum (fun k _ => du k x)]
    exact (norm_add_le _ _).trans (add_le_add seedBound.1 ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (fun k _ => (hj k).1)).trans finite)))
  have scalar : |stage seed.2.2 (fun k => (update (θ k) (raw k)).2.2) n x| ≤ B+jetBudget (θ 0) A D :=
    (abs_add_le _ _).trans (add_le_add seedBound.2 ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun k _ => (hj k).2)).trans finite)))
  constructor
  · refine (norm_smul_le s (fderiv ℝ (stage seed.1 (fun k => (update (θ k) (raw k)).1) n) x)).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left deriv hs).trans small
  · have lo := (abs_le.mp scalar).1
    linarith [mul_le_mul_of_nonneg_left lo hs]

#print axioms margins
end
end Schlafli.ConcreteNewtonStage



