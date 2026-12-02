import Schlafli.ConcreteNewtonStageBounds

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds
open scoped BigOperators NNReal
noncomputable section

/-- The constructor uses a single seed/scale margin test and the projected
right-inverse estimates in Fourier norm. No stages, jets, positivity at
successive points, series or pointwise metric estimates are supplied. -/
def ofSolver {Ω : Set Vec} (g : Metric) (domain : Set Vec) (od : IsOpen domain)
    (cv : Convex ℝ domain) (orig : 0 ∈ domain) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (included : ∀ x ∈ domain, r • x ∈ Ω)
    (seed : State) (su : ContDiff ℝ NewtonRealization.Smooth seed.1)
    (sv : ContDiff ℝ NewtonRealization.Smooth seed.2.1) (sw : ContDiff ℝ NewtonRealization.Smooth seed.2.2)
    (solve : State → Data → Raw)
    (θ e : ℕ → ℝ) (R : FiniteToSmooth.FiniteEstimates θ e)
    (extend : Data → Fin 3 → Fin 3 → Field)
    (ext : ∀ n, let b := entries g r s (orbit g r s θ solve seed n)
      ∀ x ∈ domain, ∀ i k, (extend b i k (descend x)).re = b i k x)
    {j : ℕ} (hj : 3 ≤ j)
    (energy : ∀ n i k, Summable (mass j (coeff (extend
      (entries g r s (orbit g r s θ solve seed n)) i k))))
    (size : ∀ n, R.guard n < R.ρ → ∀ i k, normAt j (extend
      (entries g r s (orbit g r s θ solve seed n)) i k) ≤ e n)
    (A : ℝ) (D : ℕ → ℝ) (ha : 0 ≤ A) (hd : ∀ m, 0 ≤ D m)
    (updates : ∀ m n, R.guard n < R.ρ → spectralBound (θ n) (rawStep g r s θ solve seed n)
      (A*(θ n)^2*e n+D m/(θ n)^m))
    (B : ℝ) (seedBound : ∀ x ∈ domain, ‖fderiv ℝ seed.1 x‖ ≤ B ∧ |seed.2.2 x| ≤ B)
    (small : s*(B+jetBudget (θ 0) A (D 14)) ≤ 1/2) : FiniteConstruction Ω g := by
  let raw := rawStep g r s θ solve seed
  let d := fun n => update (θ n) (raw n)
  have scale (n : ℕ) : 1 ≤ θ n := (bootstrap16 R n).1
  have bu := vector_increments R (fun n => (raw n).1) scale ha
    (fun m => ⟨D m,hd m,fun n h i => (updates m n h).1 i⟩)
  have bv := vector_increments R (fun n => (raw n).2.1) scale ha
    (fun m => ⟨D m,hd m,fun n h i => (updates m n h).2.1 i⟩)
  have bw := increments R (fun n => (raw n).2.2) scale (C:=A)
    (fun m => ⟨D m,fun n h => (updates m n h).2.2⟩)
  have geom (x : Vec) (hx : x ∈ domain) (n : ℕ) :=
    margins R raw seed su ha (hd 14) (updates 14) hs.le small x (seedBound x hx) n
  refine {
    domain := domain, isOpen := od, convex := cv, origin := orig,
    s := s, r := r, c := 1/2, pos_s := hs, pos_r := hr, pos_c := by norm_num,
    included := included, θ := θ, e := e, estimates := R,
    U₀ := seed.1, V₀ := seed.2.1, w₀ := seed.2.2,
    Us := fun k => (d k).1, Vs := fun k => (d k).2.1, ws := fun k => (d k).2.2,
    su := su, sv := sv, sw := sw, bu := bu, bv := bv, bw := bw,
    margin := fun n x hx => (geom x hx n).2, K := ⟨1/2, by norm_num⟩,
    small := (show (1/2:ℝ)<1 by norm_num), tangent := fun n x hx => (geom x hx n).1, error := ?_ }
  · intro x hx p q
    refine ⟨NewtonPointwise.embeddingConstant*((∑ i, |p i|)*(∑ k, |q k|)),?_⟩
    intro n hn
    let S : State := (stage seed.1 (fun k => (d k).1) n,
      stage seed.2.1 (fun k => (d k).2.1) n, stage seed.2.2 (fun k => (d k).2.2) n)
    change |(metric g (r • x) p q - ThreePolynomialSeed.dot p q)/s -
      reducedMap s S.1 S.2.1 S.2.2 x p q| ≤ _
    have eq : S = orbit g r s θ solve seed n := stage_orbit g r s θ solve seed n
    rw [eq]
    exact physical_residual g r s _ x p q hj _ (ext n x hx) (energy n) (size n hn)

#print axioms ofSolver
end
end Schlafli.ConcreteNewtonStage


