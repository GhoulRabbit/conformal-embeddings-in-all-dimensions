import Schlafli.NewtonCorrectionJets

namespace Schlafli.NewtonRetainedSize
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds NewtonPointwise ConcreteNewtonStage PhysicalNewtonResidual
noncomputable section

def coefficient (k : ℕ) : ℝ := jetFactor k*(125*(1+‖omega‖)^(k+1))
theorem positive (k : ℕ) : 0 ≤ coefficient k := by
  unfold coefficient jetFactor
  have := NewtonPointJetGauge.positive k
  positivity

theorem retained (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (v : Raw) (b : ℝ) (hb : 0 ≤ b)
    (reg : ∀ q, Summable (mass 0 (coeff (rawComponent v q))))
    (bound : ∀ q, normAt 0 (rawComponent v q) ≤ b) (x : P) :
    boundedState k x (update t v) (update_regular t v) (coefficient k*t^(k+4)*b) := by
  let C := 125*(1+‖omega‖)^(k+1)
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have est (j : ℕ) (hj : j ≤ k+1) (q : Component) :
      ‖iteratedFDeriv ℝ j (realLift t (rawComponent v q)) x‖ ≤ C*t^(k+4)*b := by
    let f := rawComponent v q
    have sl := (smoothing_bounds t (zero_lt_one.trans_le ht) 0 0 f (reg q) (reg q)).1
    simp only [Nat.add_zero,pow_zero,one_mul] at sl
    have om : ‖omega‖^j ≤ (1+‖omega‖)^(k+1) :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖omega‖ ≤ 1+‖omega‖) j).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg omega]) hj)
    exact (real_bernstein j t ht f x).trans
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left om (by norm_num)) (pow_le_pow_right₀ ht (by omega : j+3 ≤ k+4))
        (pow_nonneg (zero_le_one.trans ht) _) c0) (sl.trans (bound q)) (Real.sqrt_nonneg _)
        (mul_nonneg c0 (pow_nonneg (zero_le_one.trans ht) _)))
  have js := bounded_of_components k x (update t v) (update_regular t v) (C*t^(k+4)*b)
    (fun j hj => est j (by omega) (.inr (.inr ())))
    (fun j hj i => est (j+1) (by omega) (.inl i))
    (fun j hj i => est (j+1) (by omega) (.inr (.inl i)))
  convert js using 1 <;> unfold coefficient C <;> ring

theorem size_small (k : ℕ) (t e : ℝ) (ht : 1 ≤ t) (he : 0 ≤ e) (v : Raw)
    (A : ℝ) (hA : 0 ≤ A) (reg : ∀ q, Summable (mass 0 (coeff (rawComponent v q))))
    (low : ∀ q,normAt 0 (rawComponent v q) ≤ A*e) (x : P) :
    boundedState k x (update t v) (update_regular t v) ((coefficient k*A)*t^(k+4)*e) := by
  simpa only [mul_assoc,mul_comm,mul_left_comm] using retained k t ht v (A*e) (mul_nonneg hA he) reg low x

theorem size_cap (k a : ℕ) (t p : ℝ) (ht : 1 ≤ t) (hp : 0 ≤ p) (order : p≤t) (v : Raw)
    (A : ℝ) (hA : 0 ≤ A) (reg : ∀ q, Summable (mass 0 (coeff (rawComponent v q))))
    (high : ∀ q,normAt 0 (rawComponent v q) ≤ A*p^a) (x : P) :
    boundedState k x (update t v) (update_regular t v) ((coefficient k*A)*t^(k+4+a)) := by
  have h (q : Component) := (high q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp order a) hA)
  simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using
    retained k t ht v (A*t^a) (mul_nonneg hA (pow_nonneg (zero_le_one.trans ht) a)) reg h x

#print axioms size_small
#print axioms size_cap
end
end Schlafli.NewtonRetainedSize
