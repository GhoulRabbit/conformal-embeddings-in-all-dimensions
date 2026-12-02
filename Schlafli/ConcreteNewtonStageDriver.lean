import Schlafli.ConcreteNewtonStageRealization

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit NewtonGuard
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds
open scoped BigOperators NNReal
noncomputable section

variable {W X Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- W is the high correction space, X the low correction space, and Y
the chosen normed model for extended metric entries. The additive map
read evaluates low corrections on the fixed chart. -/
structure Spaces (W X Y : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  inc : W →L[ℝ] X
  read : X →+ State
  encode : Data → Y
  full : Raw → X
  project : ℝ → Raw → W
  evaluate : ∀ t v, read (inc (project t v)) = update t v
  low : ∀ t v, spectralBound t v ‖inc (project t v)‖

variable (F : Spaces W X Y) (g : Metric) (r s : ℝ) (seed : State)
    (solve : State → Data → Raw)

def datum (w : X) := entries g r s (seed+F.read w)
def inverseAt (w : X) := solve (seed+F.read w) (datum F g r s seed w)
def operator (w : X) : Y := -F.encode (datum F g r s seed w)

def sobolevOrbit (T : ℝ) : ℕ → W
  | 0 => 0
  | n+1 =>
    let z := sobolevOrbit T n
    z + F.project (cutoff T n) (inverseAt F g r s seed solve (F.inc z))

theorem evaluateOrbit (T : ℝ) (n : ℕ) :
    seed+F.read (F.inc (sobolevOrbit F g r s seed solve T n)) =
      orbit g r s (cutoff T) solve seed n := by
  induction n with
  | zero => simp [sobolevOrbit,orbit]
  | succ n ih =>
    rw [sobolevOrbit,map_add,map_add,← add_assoc,F.evaluate]
    unfold inverseAt datum
    rw [ih]
    rfl

/-- The primitive assumptions concern just the actual linearized operator,
the uncut right inverse, its projected error, its low norm and the quadratic
remainder. The residual sequence and every geometric stage are constructed. -/
def fromAnalyticSolver {Ω : Set Vec} (domain : Set Vec) (od : IsOpen domain)
    (cv : Convex ℝ domain) (orig : 0 ∈ domain) (hr : 0 < r) (hs : 0 < s)
    (included : ∀ x ∈ domain, r • x ∈ Ω)
    (su : ContDiff ℝ NewtonRealization.Smooth seed.1)
    (sv : ContDiff ℝ NewtonRealization.Smooth seed.2.1) (sw : ContDiff ℝ NewtonRealization.Smooth seed.2.2)
    (T A B ρ : ℝ) (K D : ℕ → ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hρ : 0 < ρ)
    (hk : ∀ m, 0 ≤ K m) (hd : ∀ m, 0 ≤ D m)
    (hT : firstCutoff (2*B*A^2) (K 28+2*B*(D 28)^2) (A+D 28) ρ ≤ T)
    (init : ‖F.encode (datum F g r s seed 0)‖ ≤ 1/T^16)
    (L : X → X →L[ℝ] Y)
    (linearSolve : ∀ n, let z := sobolevOrbit F g r s seed solve T n
      ‖z‖ < ρ → L (F.inc z) (F.full (inverseAt F g r s seed solve (F.inc z))) =
        F.encode (datum F g r s seed (F.inc z)))
    (quadratic : ∀ n, let z := sobolevOrbit F g r s seed solve T n
      let v := inverseAt F g r s seed solve (F.inc z)
      let d := F.inc (F.project (cutoff T n) v)
      ‖z‖ < ρ → ‖operator F g r s seed (F.inc z + d) - operator F g r s seed (F.inc z) -
        L (F.inc z) d‖ ≤ B*‖d‖^2)
    (highTail : ∀ m n, let z := sobolevOrbit F g r s seed solve T n
      let v := inverseAt F g r s seed solve (F.inc z)
      ‖z‖ < ρ → ‖L (F.inc z) (F.full v - F.inc (F.project (cutoff T n) v))‖ ≤ K m/(cutoff T n)^m)
    (lowSize : ∀ m n, let z := sobolevOrbit F g r s seed solve T n
      let v := inverseAt F g r s seed solve (F.inc z)
      ‖z‖ < ρ → ‖F.inc (F.project (cutoff T n) v)‖ ≤
        A*(cutoff T n)^2*‖F.encode (datum F g r s seed (F.inc z))‖+D m/(cutoff T n)^m)
    (band : ∀ t v, 1 ≤ t → ‖F.project t v‖ ≤ t^3*‖F.inc (F.project t v)‖)
    (extend : Data → Fin 3 → Fin 3 → Field) {j : ℕ} (hj : 3 ≤ j)
    (ext : ∀ n, let v := datum F g r s seed (F.inc (sobolevOrbit F g r s seed solve T n))
      ∀ x ∈ domain, ∀ i k, (extend v i k (descend x)).re = v i k x)
    (energy : ∀ n, let v := datum F g r s seed (F.inc (sobolevOrbit F g r s seed solve T n))
      ∀ i k, Summable (mass j (coeff (extend v i k))))
    (component : ∀ n, let v := datum F g r s seed (F.inc (sobolevOrbit F g r s seed solve T n))
      ∀ i k, normAt j (extend v i k) ≤ ‖F.encode v‖)
    (Bseed : ℝ) (seedBound : ∀ x ∈ domain, ‖fderiv ℝ seed.1 x‖ ≤ Bseed ∧ |seed.2.2 x| ≤ Bseed)
    (small : s*(Bseed+jetBudget T A (D 14)) ≤ 1/2) : FiniteConstruction Ω g := by
  let z := sobolevOrbit F g r s seed solve T
  let v := fun n => inverseAt F g r s seed solve (F.inc (z n))
  let d := fun n => F.project (cutoff T n) (v n)
  let P := operator F g r s seed
  let θ := cutoff T
  let e := fun n => ‖(0:Y)-P (F.inc (z n))‖
  have resid (w : X) : (0:Y)-P w = F.encode (datum F g r s seed w) := by simp [P,operator]
  have one : 1 ≤ T := by
    have hh := (firstCutoff_ok (2*B*A^2) (K 28+2*B*(D 28)^2) (A+D 28) ρ hρ).1
    linarith
  let R : FiniteToSmooth.FiniteEstimates θ e :=
    of_updates F.inc P 0 z d (fun n => F.full (v n)) (fun n => L (F.inc (z n))) A B ρ K D
      ha hb hk hd hρ rfl (fun _ => rfl) T hT (by rw [resid]; exact init)
      (fun n h => by rw [resid]; exact linearSolve n h)
      quadratic highTail (fun m n h => by rw [resid]; exact lowSize m n h)
      (fun n _ => band _ _ (cutoff_ge_one one n))
  have repr (n : ℕ) : datum F g r s seed (F.inc (z n)) = entries g r s (orbit g r s θ solve seed n) := by
    unfold datum; rw [evaluateOrbit]
  have raw (n : ℕ) : v n = rawStep g r s θ solve seed n := by
    unfold v inverseAt rawStep
    rw [repr,evaluateOrbit]
  refine ofSolver g domain od cv orig hr hs included seed su sv sw solve θ e R extend ?_ hj ?_ ?_
    A D ha hd ?_ Bseed seedBound small
  · intro n
    rw [← repr]
    exact ext n
  · intro n i k
    rw [← repr]
    exact energy n i k
  · intro n _ i k
    rw [← repr]
    change _ ≤ ‖(0:Y)-P (F.inc (z n))‖
    rw [resid]; exact component n i k
  · intro m n hn
    have a := lowSize m n hn
    have q := F.low (cutoff T n) (v n)
    rw [← raw]
    change spectralBound _ _ (A * (cutoff T n)^2 * ‖(0:Y)-P (F.inc (z n))‖ + _)
    rw [resid]
    exact ⟨fun i => (q.1 i).trans a,fun i => (q.2.1 i).trans a,q.2.2.trans a⟩

#print axioms fromAnalyticSolver
end
end Schlafli.ConcreteNewtonStage
