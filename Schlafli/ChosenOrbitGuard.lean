import Schlafli.ChosenOrbitSolver
import Schlafli.PolynomialLossNewton
import Schlafli.NewtonBandTriangle


namespace Schlafli.ChosenOrbitGuard
open Set ParameterVariation ThreePolynomialSeed ThreeParameterMap ConcreteNewtonStage ThreeMovingPencil
open NewtonFourierTail NewtonTorusSmoothing NewtonPhysicalBounds FourierRawJetBounds
open scoped ContDiff
noncomputable section
set_option maxRecDepth 650
set_option maxHeartbeats 850000

def K := max 1 (multiplier 7)
theorem one_le_K : 1≤K := le_max_left _ _
theorem nonneg_K : 0≤K := zero_le_one.trans one_le_K

def entry (v : Raw) : Six→Field := Sum.elim v.1 ![v.2.1 0,v.2.1 1,v.2.2]

def block (t : ℝ) (v : Raw) := ∑ q, K*normAt 10 (smooth t (entry v q))
def guard (θ : ℕ→ℝ) (v : ℕ→Raw) (n : ℕ) := ∑ j∈Finset.range n,block (θ j) (v j)

theorem band_bound (n : ℕ) {t : ℝ} (ht : 0≤t) (F : Field) :
    normAt n (smooth t F) ≤ t^n * normAt 0 (smooth t F) := by
  let f := smooth t F
  have idem : low t (coeff f)=coeff f := by
    dsimp [f]; rw [coeff_smooth]; funext k; by_cases h : weight k≤t <;> simp [low,h]
  have h := (low_gain t ht 0 n (coeff f) (parseval_zero f).1).2
  rw [idem,Nat.zero_add] at h
  exact h

private theorem entry_le (t : ℝ) (v : Raw) {b : ℝ} (h : spectralBound t v b) (q : Six) :
    normAt 0 (smooth t (entry v q))≤b := by
  rcases q with j|j
  · exact h.1 j
  · fin_cases j
    · exact h.2.1 0
    · exact h.2.1 1
    · exact h.2.2

theorem block_le {t : ℝ} (ht : 0≤t) (v : Raw) {b : ℝ} (h : spectralBound t v b) :
    block t v ≤ 6*K*t^10*b := by
  have bound (q) : K*normAt 10 (smooth t (entry v q))≤K*(t^10*b) :=
    mul_le_mul_of_nonneg_left ((band_bound 10 ht _).trans (mul_le_mul_of_nonneg_left (entry_le t v h q) (by positivity))) nonneg_K
  unfold block
  exact (Finset.sum_le_sum (fun q _ => bound q)).trans_eq (by simp [Six,ThreeMovingPencil.I]; ring)

theorem component_le (θ : ℕ→ℝ) (v : ℕ→Raw) (n : ℕ) (q : Six) :
    ∑ j∈Finset.range n, multiplier 7*normAt 10 (smooth (θ j) (entry (v j) q)) ≤ guard θ v n := by
  apply Finset.sum_le_sum; intro j _
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.sqrt_nonneg _)).trans
    (Finset.single_le_sum (f:=fun k : Six => K*normAt 10 (smooth (θ j) (entry (v j) k)))
      (fun _ _ => mul_nonneg nonneg_K (Real.sqrt_nonneg _)) (Finset.mem_univ q))

/-- The same cumulative bound controls the actual H^10 norm of the finite
ambient Fourier background in every one of the six fields. -/
theorem ambient (θ : ℕ→ℝ) (v : ℕ→Raw) (n : ℕ) (T : ℝ)
    (earlier : ∀ j<n,θ j≤T) (q : Six) :
    normAt 10 (ConcreteNewtonStage.ambient θ (fun j => entry (v j) q) n) ≤ guard θ v n := by
  apply (NewtonBandTriangle.ambient_guard θ (fun j => entry (v j) q) n T 10 earlier).trans
  apply Finset.sum_le_sum
  intro j _
  exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_K).trans
    (Finset.single_le_sum (f:=fun k : Six => K*normAt 10 (smooth (θ j) (entry (v j) k)))
      (fun _ _ => mul_nonneg nonneg_K (Real.sqrt_nonneg _)) (Finset.mem_univ q))

theorem guard_zero (θ : ℕ→ℝ) (v : ℕ→Raw) : guard θ v 0 = 0 := by simp [guard]

/-- Polynomial-loss step needed by the scalar Newton driver. It consumes only
the current low-norm correction estimate at tail order 26. -/
theorem move (q : ℕ) (θ : ℕ→ℝ) (v : ℕ→Raw) (n : ℕ) (hθ : 0<θ n)
    (A D e : ℝ) (step : spectralBound (θ n) (v n) (A*(θ n)^q*e+D/(θ n)^26)) :
    guard θ v (n+1) ≤ guard θ v n+(6*K*A)*(θ n)^(q+10)*e+(6*K*D)/(θ n)^16 := by
  rw [guard,Finset.sum_range_succ]
  change guard θ v n+_≤_
  apply (add_le_add_left (block_le hθ.le _ step) _).trans_eq
  rw [pow_add]; field_simp [hθ.ne']; ring

/-- A single scalar guard opens the true right inverse on the actual orbit. -/
theorem issued :
    ∃ η M G H : ℝ, 0<η ∧ 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (g : Metric) (r s : ℝ) (θ : ℕ→ℝ) (n : ℕ), |s|≤η → (∀ j∈Finset.range n,1≤θ j) →
    let solve := ChosenStageSolver.solve M G H s
    let f := rawStep g r s θ solve ChosenOrbitSolver.seed
    let z := orbit g r s θ solve ChosenOrbitSolver.seed n
    guard θ f n < η → ∀ R : ℝ, 1/128<R →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g (r • x) i j) (Metric.ball 0 R)) →
    (∀ x∈SeedBallTrace.smallBall, ∀ i j,g (r • x) i j=g (r • x) j i) →
    ChosenStageSolver.Issued M G H s z (entries g r s z) := by
  obtain ⟨η,M,G,H,hη,hm,hg,hh,run⟩ := ChosenOrbitSolver.issued
  refine ⟨η,M,G,H,hη,hm,hg,hh,?_⟩
  intro g r s θ n hs hθ solve f z guardN R hr sm sym
  apply run g r s θ n hs hθ _ _ _ R hr sm sym
  · intro i; exact (component_le θ f n (.inl i)).trans guardN.le
  · intro i; fin_cases i
    · exact (component_le θ f n (.inr 0)).trans guardN.le
    · exact (component_le θ f n (.inr 1)).trans guardN.le
  · exact (component_le θ f n (.inr 2)).trans guardN.le

/-- The scalar finite-estimate structure uses the actual six-component guard
and accepts an arbitrary fixed loss q. The only analytic inputs are the
guarded residual recurrence and the true low-norm update estimate. -/
def estimates (θ e : ℕ→ℝ) (v : ℕ→Raw) (q J : ℕ) (C A D η : ℝ) (E : ℕ→ℝ)
    (hq : q≤J) (hd : q+10≤4*J)
    (h₀ : 4≤θ 0) (one : ∀ n,1≤θ n) (step : ∀ n,θ (n+1)=θ n^(3/2:ℝ))
    (he : ∀ n,0≤e n) (hc : 0≤C) (ha : 0≤A) (hD : 0≤D) (hE : ∀ m,0≤E m) (hr : 0<η)
    (init : θ 0^(4*J+16)*e 0≤1) (size : C+E (28+6*J)≤θ 0^4)
    (budget : (6*K*A+6*K*D)/θ 0^11≤η/2)
    (rec : ∀ m n, guard θ v n<η → e (n+1)≤C*θ n^(2*q)*(e n)^2+E m/θ n^m)
    (low : ∀ n,guard θ v n<η → spectralBound (θ n) (v n) (A*θ n^q*e n+D/θ n^26)) :
    FiniteToSmooth.FiniteEstimates θ (PolynomialLossNewton.measured θ e J) :=
  PolynomialLossNewton.estimates θ e (guard θ v) q (q+10) J C (6*K*A) (6*K*D) η E
    hq hd h₀ one step he hc (mul_nonneg (mul_nonneg (by norm_num) nonneg_K) ha)
    (mul_nonneg (mul_nonneg (by norm_num) nonneg_K) hD) hE hr (guard_zero θ v).le init size budget rec
    (fun n h => move q θ v n (zero_lt_one.trans_le (one n)) A D (e n) (low n h))

#print axioms estimates
#print axioms move
#print axioms issued
end
end Schlafli.ChosenOrbitGuard
