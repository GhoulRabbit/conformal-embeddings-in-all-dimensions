import Schlafli.NewtonGuard

namespace Schlafli.PolynomialLossNewton
open FiniteToSmooth NewtonGuard
noncomputable section

/-- Renormalizing the measured residual permits any fixed derivative loss in
the scalar Newton estimates. The actual iterates, frequencies and domain are
unchanged. The target metric must have a correspondingly smaller initial error. -/
def measured (θ e : ℕ → ℝ) (J : ℕ) (n : ℕ) := θ n^(4*J)*e n

private theorem scale_power (θ : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ θ n)
    (step : ∀ n, θ (n+1)=θ n^(3/2:ℝ)) (n J : ℕ) :
    θ (n+1)^(4*J) = θ n^(6*J) := by
  have eq : θ (n+1)^2 = θ n^3 := by
    rw [step,← Real.rpow_natCast (θ n^(3/2:ℝ)) 2,← Real.rpow_mul (nonneg n)]
    rw [show (3/2:ℝ)*(2:ℕ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  calc
    θ (n+1)^(4*J) = (θ (n+1)^2)^(2*J) := by rw [←pow_mul,show 2*(2*J)=4*J by omega]
    _ = (θ n^3)^(2*J) := by rw [eq]
    _ = θ n^(6*J) := by rw [←pow_mul,show 3*(2*J)=6*J by omega]

def estimates (θ e guard : ℕ → ℝ) (q d J : ℕ) (C A B ρ : ℝ) (K : ℕ → ℝ)
    (hq : q ≤ J) (hd : d ≤ 4*J)
    (h₀ : 4 ≤ θ 0) (one : ∀ n, 1 ≤ θ n) (step : ∀ n, θ (n+1)=θ n^(3/2:ℝ))
    (he : ∀ n, 0 ≤ e n) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : ∀ m, 0 ≤ K m) (hr : 0 < ρ) (g₀ : guard 0 ≤ 0)
    (init : θ 0^(4*J+16)*e 0 ≤ 1)
    (size : C+K (28+6*J) ≤ θ 0^4) (budget : (A+B)/θ 0^11 ≤ ρ/2)
    (rec : ∀ m n, guard n < ρ →
      e (n+1) ≤ C*θ n^(2*q)*(e n)^2+K m/θ n^m)
    (move : ∀ n, guard n < ρ →
      guard (n+1) ≤ guard n+A*θ n^d*e n+B/θ n^16) :
    FiniteEstimates θ (measured θ e J) := by
  have rec' (m n : ℕ) (hg : guard n < ρ) :
      measured θ e J (n+1) ≤ C*θ n^4*(measured θ e J n)^2+K (m+6*J)/θ n^m := by
    let x := θ n
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one (one n)
    have hpol : x^(6*J+2*q) ≤ x^(8*J+4) := pow_le_pow_right₀ (one n) (by omega)
    have htail : x^(6*J)*(K (m+6*J)/x^(m+6*J)) = K (m+6*J)/x^m := by
      rw [pow_add]; field_simp; ring
    have hh := mul_le_mul_of_nonneg_left (rec (m+6*J) n hg) (pow_nonneg hx.le (6*J))
    unfold measured
    rw [scale_power θ (fun k => (one k).trans' zero_le_one) step n J]
    apply hh.trans
    change x^(6*J)*(C*x^(2*q)*(e n)^2+K (m+6*J)/x^(m+6*J)) ≤ _
    rw [mul_add,htail]
    apply add_le_add_right
    calc
      x^(6*J)*(C*x^(2*q)*(e n)^2) = x^(6*J+2*q)*(C*(e n)^2) := by rw [pow_add]; ring
      _ ≤ x^(8*J+4)*(C*(e n)^2) := mul_le_mul_of_nonneg_right hpol (mul_nonneg hc (sq_nonneg _))
      _ = C*x^4*(x^(4*J)*e n)^2 := by rw [pow_add,show 8*J=4*J*2 by omega,pow_mul]; ring
  refine {
    guard := guard, ρ := ρ, C := C, D := K (28+6*J), H := A+B, scale0 := h₀,
    scaleStep := step, nonneg := fun n => mul_nonneg (pow_nonneg ((one n).trans' zero_le_one) _) (he n),
    C_nonneg := hc, H_nonneg := add_nonneg ha hb, radius := hr, initial := ?_, guard0 := g₀,
    startupSize := size, displacement := budget, step := ?_,
    tails := fun m => ⟨K (m+6*J),hk _,rec' m⟩ }
  · unfold measured; rw [pow_add] at init; nlinarith only [init]
  · intro n hg start
    refine ⟨rec' 28 n hg, (move n hg).trans ?_⟩
    let x := θ n
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one (one n)
    have hm : measured θ e J n ≤ 1/x^16 := (le_div_iff₀ (pow_pos hx 16)).mpr start
    have hsmall : x^d*e n ≤ 1/x^16 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one n) hd) (he n)).trans hm
    have scale : 1/x^16 ≤ 1/x^11 := one_div_le_one_div_of_le (pow_pos hx 11)
      (pow_le_pow_right₀ (one n) (by decide : 11 ≤ 16))
    change guard n+A*x^d*e n+B/x^16 ≤ guard n+(A+B)/x^11
    have xs := mul_le_mul_of_nonneg_left (hsmall.trans scale) ha
    have bs := mul_le_mul_of_nonneg_left scale hb
    rw [add_div]
    simp only [div_eq_mul_inv,one_mul] at xs bs ⊢
    nlinarith only [xs,bs]

#print axioms estimates
end
end Schlafli.PolynomialLossNewton
