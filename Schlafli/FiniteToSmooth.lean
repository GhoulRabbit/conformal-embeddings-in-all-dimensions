import Schlafli.NewtonGain
import Schlafli.NashSmoothLimit

namespace Schlafli.FiniteToSmooth
open ThreePolynomialSeed ThreeParameterMap NashSmoothLimit Filter
open scoped Topology
noncomputable section

/-- The scalar inequalities are required only while the current background
is admissible. Constants at different tail orders may grow arbitrarily. -/
structure FiniteEstimates (θ e : ℕ → ℝ) where
  guard : ℕ → ℝ
  ρ : ℝ
  C : ℝ
  D : ℝ
  H : ℝ
  scale0 : 4 ≤ θ 0
  scaleStep : ∀ n, θ (n+1)=θ n^(3/2:ℝ)
  nonneg : ∀ n, 0 ≤ e n
  C_nonneg : 0 ≤ C
  H_nonneg : 0 ≤ H
  radius : 0 < ρ
  initial : e 0*θ 0^16 ≤ 1
  guard0 : guard 0 ≤ 0
  startupSize : C+D ≤ θ 0^4
  displacement : H/θ 0^11 ≤ ρ/2
  step : ∀ n, guard n < ρ → e n*θ n^16 ≤ 1 →
    e (n+1) ≤ C*θ n^4*e n^2 + D/θ n^28 ∧ guard (n+1) ≤ guard n+H/θ n^11
  tails : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, guard n < ρ →
    e (n+1) ≤ C*θ n^4*e n^2 + K/θ n^m

variable {θ e : ℕ → ℝ}

private theorem scale_facts (R : FiniteEstimates θ e) : ∀ n, θ 0 ≤ θ n ∧
    2*θ n ≤ θ (n+1) ∧ θ (n+1)^2=θ n^3 := by
  have expand (n : ℕ) (hn : 0 < θ n) : θ (n+1)=θ n*Real.sqrt (θ n) := by
    rw [R.scaleStep,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hn,
      Real.rpow_one,← Real.sqrt_eq_rpow]
  have next (n : ℕ) (hi : θ 0 ≤ θ n) : 2*θ n ≤ θ (n+1) := by
    have hp : 0 < θ n := by linarith [R.scale0]
    have hs : 2 ≤ Real.sqrt (θ n) := by
      nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (θ n),R.scale0]
    rw [expand n hp,mul_comm]
    exact mul_le_mul_of_nonneg_left hs hp.le
  have base (n : ℕ) : θ 0 ≤ θ n := by
    induction n with
    | zero => exact le_rfl
    | succ n h => linarith [next n h,R.scale0]
  intro n
  have hp : 0 < θ n := by linarith [base n,R.scale0]
  refine ⟨base n,next n (base n),?_⟩
  rw [expand n hp,mul_pow,Real.sq_sqrt hp.le]; ring

theorem guard_and_decay (R : FiniteEstimates θ e) :
    (∀ n, R.guard n < R.ρ) ∧
    (∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, θ n^m*e n ≤ K) ∧
    Tendsto e atTop (𝓝 0) := by
  have sf := scale_facts R
  have ht : ∀ n, 1 ≤ θ n := fun n => by linarith [(sf n).1,R.scale0]
  have hx : ∀ n, R.C+R.D ≤ θ n^4 :=
    fun n => R.startupSize.trans (pow_le_pow_left₀ (by linarith [R.scale0]) (sf n).1 4)
  have init := NewtonGain.guarded_startup ht (fun n => (sf n).2.2)
    (fun n => (sf n).2.1) R.nonneg R.C_nonneg R.H_nonneg R.radius
    R.initial R.guard0 hx R.displacement R.step
  have tails : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ NewtonGain.ResidualBound θ e R.C C m := by
    intro m
    obtain ⟨C,hC,h⟩ := R.tails m
    exact ⟨C,hC,fun n => h n (init n).2⟩
  have rapid := NewtonGain.all_orders ht (fun n => (sf n).2.2) R.nonneg
    R.C_nonneg tails (fun n => (init n).1)
  have power : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, θ n^m*e n ≤ K := by
    intro m
    obtain ⟨K,hK,h⟩ := rapid m
    exact ⟨K,hK,fun n => by simpa only [mul_comm] using h n⟩
  have sum := summable_bernstein θ e (by linarith [R.scale0]) R.scaleStep R.nonneg power 0
  exact ⟨fun n => (init n).2,power,(by simpa using sum.tendsto_atTop_zero)⟩

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The finite estimates on a correction may pay a different polynomial
cutoff loss at each derivative order. A 1/θ tail suffices *after* that order
has been fixed. The PDE supplies it by choosing a sufficiently high tail order. -/
def IncrementBounds (R : FiniteEstimates θ e) (u : ℕ → E → V) : Prop :=
  (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (u n)) ∧
    ∀ j : ℕ, ∃ (q : ℕ) (B D : ℝ), ∀ n, R.guard n < R.ρ → ∀ x,
      ‖iteratedFDeriv ℝ j (u n) x‖ ≤ B*(θ n^q*e n)+D/θ n

theorem increments_controlled (R : FiniteEstimates θ e) {u : ℕ → E → V}
    (bu : IncrementBounds R u) : Controlled u := by
  obtain ⟨guard,rapid,_⟩ := guard_and_decay R
  obtain ⟨hu,bd⟩ := bu
  choose q B D bound using bd
  have base : 2 ≤ θ 0 := by linarith [R.scale0]
  have hs (j : ℕ) := (summable_bernstein θ e base R.scaleStep R.nonneg rapid (q j)).mul_left (B j)
  have ht : Summable (fun n => (θ n)⁻¹) := by
    simpa using (displacement_budget θ base R.scaleStep 0).1
  refine ⟨hu,fun j n => B j*(θ n^q j*e n)+D j/θ n,fun j => ?_,
    fun j n x => bound j n (guard n) x⟩
  simpa only [div_eq_mul_inv] using (hs j).add (ht.mul_left (D j))

/-- Given only uniform finite-step inequalities and the pointwise comparison
of the actual error with its low norm, the summed functions solve the true
geometric equation. No convergence or summability appears among the hypotheses. -/
theorem finite_steps_solve (R : FiniteEstimates θ e) (s : ℝ) (D : Set Vec)
    (h : Vec → Vec → Vec → ℝ) (U₀ : Vec → Vec) (V₀ : Vec → Normal) (w₀ : Vec → ℝ)
    (U : ℕ → Vec → Vec) (V : ℕ → Vec → Normal) (w : ℕ → Vec → ℝ)
    (su : ContDiff ℝ (↑(⊤ : ℕ∞)) U₀) (sv : ContDiff ℝ (↑(⊤ : ℕ∞)) V₀)
    (sw : ContDiff ℝ (↑(⊤ : ℕ∞)) w₀)
    (bu : IncrementBounds R U) (bv : IncrementBounds R V) (bw : IncrementBounds R w)
    (pointwise : ∀ x ∈ D, ∀ p q, ∃ M : ℝ, ∀ n, R.guard n < R.ρ →
      |h x p q-reducedMap s (stage U₀ U n) (stage V₀ V n) (stage w₀ w n) x p q| ≤ M*e n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (solution U₀ U) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (solution V₀ V) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞)) (solution w₀ w) ∧ ∀ x ∈ D, ∀ p q,
      reducedMap s (solution U₀ U) (solution V₀ V) (solution w₀ w) x p q = h x p q := by
  apply solve_from_series s D h U₀ V₀ w₀ U V w su sv sw
    (increments_controlled R bu) (increments_controlled R bv) (increments_controlled R bw)
  obtain ⟨guard,_,lim⟩ := guard_and_decay R
  intro x hx p q
  obtain ⟨M,hm⟩ := pointwise x hx p q
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => hm n (guard n))
  simpa using (tendsto_const_nhds (x:=M) (f:=atTop)).mul lim

#print axioms guard_and_decay
#print axioms increments_controlled
#print axioms finite_steps_solve
end
end Schlafli.FiniteToSmooth
