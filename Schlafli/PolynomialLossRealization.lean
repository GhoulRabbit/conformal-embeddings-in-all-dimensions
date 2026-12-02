import Schlafli.PolynomialLossNewton
import Schlafli.ConcreteNewtonStageRealization
namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds
open scoped BigOperators NNReal
noncomputable section

def realize_polynomial_loss {Ω : Set Vec} (g : Metric) (domain : Set Vec) (od : IsOpen domain)
    (cv : Convex ℝ domain) (orig : 0 ∈ domain) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (included : ∀ x ∈ domain, r • x ∈ Ω)
    (seed : State) (su : ContDiff ℝ NewtonRealization.Smooth seed.1)
    (sv : ContDiff ℝ NewtonRealization.Smooth seed.2.1) (sw : ContDiff ℝ NewtonRealization.Smooth seed.2.2)
    (solve : State → Data → Raw)
    (θ e guard : ℕ → ℝ) (q d J : ℕ) (C A₀ B₀ ρ : ℝ) (K : ℕ → ℝ)
    (hq : q ≤ J) (hd : d ≤ 4*J)
    (h₀ : 4 ≤ θ 0) (one : ∀ n, 1 ≤ θ n) (step : ∀ n, θ (n+1)=θ n^(3/2:ℝ))
    (he : ∀ n, 0 ≤ e n) (hc : 0 ≤ C) (ha₀ : 0 ≤ A₀) (hb₀ : 0 ≤ B₀)
    (hk : ∀ m, 0 ≤ K m) (hrho : 0 < ρ) (g₀ : guard 0 ≤ 0)
    (init : θ 0^(4*J+16)*e 0 ≤ 1)
    (startSize : C+K (28+6*J) ≤ θ 0^4) (budget : (A₀+B₀)/θ 0^11 ≤ ρ/2)
    (rec : ∀ m n, guard n < ρ → e (n+1) ≤ C*θ n^(2*q)*(e n)^2+K m/θ n^m)
    (move : ∀ n, guard n < ρ → guard (n+1) ≤ guard n+A₀*θ n^d*e n+B₀/θ n^16)
    (extend : Data → Fin 3 → Fin 3 → Field)
    (ext : ∀ n, let b := entries g r s (orbit g r s θ solve seed n)
      ∀ x ∈ domain, ∀ i k, (extend b i k (descend x)).re = b i k x)
    {j : ℕ} (hj : 3 ≤ j)
    (energy : ∀ n i k, Summable (mass j (coeff (extend
      (entries g r s (orbit g r s θ solve seed n)) i k))))
    (size : ∀ n, guard n < ρ → ∀ i k, normAt j (extend
      (entries g r s (orbit g r s θ solve seed n)) i k) ≤ e n)
    (A : ℝ) (D : ℕ → ℝ) (ha : 0 ≤ A) (hD : ∀ m, 0 ≤ D m)
    (updates : ∀ m n, guard n < ρ → spectralBound (θ n) (rawStep g r s θ solve seed n)
      (A*(θ n)^q*e n+D m/(θ n)^m))
    (B : ℝ) (seedBound : ∀ x ∈ domain, ‖fderiv ℝ seed.1 x‖ ≤ B ∧ |seed.2.2 x| ≤ B)
    (small : s*(B+jetBudget (θ 0) A (D 14)) ≤ 1/2) : FiniteConstruction Ω g := by
  let R := PolynomialLossNewton.estimates θ e guard q d J C A₀ B₀ ρ K hq hd h₀ one step he hc
    ha₀ hb₀ hk hrho g₀ init startSize budget rec move
  apply ofSolver g domain od cv orig hr hs included seed su sv sw solve θ
    (PolynomialLossNewton.measured θ e J) R extend ext hj energy ?_ A D ha hD ?_ B seedBound small
  · intro n hn i k
    apply (size n hn i k).trans
    exact le_mul_of_one_le_left (he n) (one_le_pow₀ (one n))
  · intro m n hn
    have v := updates m n hn
    have u : θ n^q ≤ θ n^(2+4*J) := pow_le_pow_right₀ (one n) (by omega)
    have l : A*θ n^q*e n ≤ A*θ n^2*PolynomialLossNewton.measured θ e J n := by
      simpa only [pow_add,PolynomialLossNewton.measured,mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (he n)) ha
    have b := add_le_add_right l (D m/θ n^m)
    exact ⟨fun i => (v.1 i).trans b, fun i => (v.2.1 i).trans b,v.2.2.trans b⟩

#print axioms realize_polynomial_loss
end
end Schlafli.ConcreteNewtonStage
