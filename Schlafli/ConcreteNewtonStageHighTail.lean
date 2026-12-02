import Schlafli.ConcreteNewtonStageBallTail

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit
open NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail MeasureTheory JetGrowth
noncomputable section
abbrev Component := Sum (Fin 3) (Sum (Fin 2) Unit)
def component (z : State) : Component → P → ℝ
  | Sum.inl k => fun x => z.1 x k
  | Sum.inr (Sum.inl k) => fun x => z.2.1 x k
  | Sum.inr (Sum.inr _) => z.2.2

def rawComponent (z : Raw) : Component → Field
  | Sum.inl k => z.1 k
  | Sum.inr (Sum.inl k) => z.2.1 k
  | Sum.inr (Sum.inr _) => z.2.2

theorem orbitComponent (g : Metric) (r s : ℝ) (θ : ℕ → ℝ)
    (solve : State → Data → Raw) (seed : State) (n : ℕ) (a : Component) :
    component (orbit g r s θ solve seed n) a =
    stage (component seed a) (fun k => realLift (θ k) (rawComponent (rawStep g r s θ solve seed k) a)) n := by
  rw [← stage_orbit]
  funext x
  rcases a with (i|i|i) <;> simp [component,rawComponent,stage,update,Finset.sum_apply]

/-- Selected states can include n=0: its empty partial sum is bounded by
every cutoff. No assumption is imposed on the states outside the guard. -/
theorem guardedStateGrowth {I : Type*} (idx : I → ℕ) (prev : I → ℝ)
    (g : Metric) (r s : ℝ) (θ : ℕ → ℝ) (solve : State → Data → Raw) (seed : State)
    {K : Set P} (hk : IsCompact K) (ht : ∀ i, 1 ≤ prev i)
    (le : ∀ i j, j < idx i → θ j ≤ prev i)
    (ref : ∀ a k, ContDiff ℝ (k:ℕ) (component seed a))
    (M : ℝ) (hm : 0 ≤ M) (guard : ∀ i a, normAt 0 (ambient θ
      (fun k => rawComponent (rawStep g r s θ solve seed k) a) (idx i)) ≤ M) :
    ∀ a, JetGrowth prev K 3 (fun i => component (orbit g r s θ solve seed (idx i)) a) := by
  intro a
  let v := fun k => rawComponent (rawStep g r s θ solve seed k) a
  have band (i : I) := ambient_within θ v (idx i) (prev i) (le i)
  have repr (i : I) : (fun x => (ambient θ v (idx i) (descend x)).re) =
      realLift (prev i) (ambient θ v (idx i)) := by
    funext x
    change _ = (smooth (prev i) _ (descend x)).re
    rw [banded_fixed (band i)]
  have A : JetGrowth prev K 3 (fun i x => (ambient θ v (idx i) (descend x)).re) := by
    refine ⟨fun i j => by rw [repr]; exact Complex.reCLM.contDiff.comp (lift_smooth _ _),fun j => ?_⟩
    refine ⟨125*‖omega‖^j*M,by positivity,fun i x _ => ?_⟩
    rw [repr]
    have bb := real_bernstein j _ (ht i) (ambient θ v (idx i)) x
    rw [banded_fixed (band i)] at bb
    exact bb.trans ((mul_le_mul_of_nonneg_left (guard i a) (by have := ht i; positivity)).trans_eq (by ring))
  have H := ((fixed ht K hk (Set.Subset.rfl) _ (ref a)).weaken ht (by decide : 0 ≤ 3)).add A
  simpa only [orbitComponent,stage,ambient_pullback] using H

abbrev Pair := Fin 3 × Fin 3

/-- The bound now concerns the actual inverse chosen by the physical Newton
orbit, for every finite stage in the admissible subset, simultaneously on
all six output components. The sole analytic estimate on the inverse is
the extended bound (L) applied to the fixed-ball error and background. -/
theorem uniformInverseTail {I : Type*} (idx : I → ℕ) (prev : I → ℝ)
    (g : Metric) (r s : ℝ) (θ : ℕ → ℝ) (solve : State → Data → Raw) (seed : State)
    {K : Set P} (hk : IsCompact K) (μ : Measure P) [IsLocallyFiniteMeasure μ]
    (ht : ∀ i, 1 ≤ θ (idx i)) (hx : ∀ i, 1 ≤ prev i)
    (adj : ∀ i, (θ (idx i))^2 = (prev i)^3) (le : ∀ i j, j < idx i → θ j ≤ prev i)
    (ref : ∀ a k, ContDiff ℝ (k:ℕ) (component seed a))
    (target : ∀ p q : Fin 3, ∀ j : ℕ, ContDiff ℝ j (fun x =>
      (metric g (r • x) (MovingMetricIdentity.basis p) (MovingMetricIdentity.basis q) -
      ThreePolynomialSeed.dot (MovingMetricIdentity.basis p) (MovingMetricIdentity.basis q))/s))
    (M : ℝ) (hm : 0 ≤ M) (guard : ∀ i a, normAt 0 (ambient θ
      (fun k => rawComponent (rawStep g r s θ solve seed k) a) (idx i)) ≤ M)
    (regular : ∀ i a j, Summable (mass j (coeff (rawComponent (rawStep g r s θ solve seed (idx i)) a))))
    (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (tame : ∀ i a j, 4 ≤ j →
      let z := orbit g r s θ solve seed (idx i)
      let b : Pair → P → ℝ := fun k => entries g r s z k.1 k.2
      normAt j (rawComponent (rawStep g r s θ solve seed (idx i)) a) ≤ L j *
        (multiNorm μ K (j+1) b+(1+multiNorm μ K (j+3) (component z))*multiNorm μ K 4 b))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i a,
      let v := rawComponent (rawStep g r s θ solve seed (idx i)) a
      normAt 5 (v-smooth (θ (idx i)) v) ≤ C/(θ (idx i))^m := by
  let z := fun i => orbit g r s θ solve seed (idx i)
  let b : I → Pair → P → ℝ := fun i k => entries g r s (z i) k.1 k.2
  have Z := guardedStateGrowth idx prev g r s θ solve seed hk hx le ref M hm guard
  have E (k : Pair) : JetGrowth prev K 11 (fun i => b i k) := by
    have e := actualResidualGrowth hx hk (Set.Subset.rfl) _ (target k.1 k.2) s z
      (fun k => Z (.inl k)) (fun k => Z (.inr (.inl k))) (Z (.inr (.inr ())))
      (MovingMetricIdentity.basis k.1) (MovingMetricIdentity.basis k.2)
    have repr : (fun i => b i k) = (fun i x =>
        (metric g (r • x) (MovingMetricIdentity.basis k.1) (MovingMetricIdentity.basis k.2)
          - ThreePolynomialSeed.dot (MovingMetricIdentity.basis k.1) (MovingMetricIdentity.basis k.2))/s -
        reducedMap s (z i).1 (z i).2.1 (z i).2.2 x (MovingMetricIdentity.basis k.1)
          (MovingMetricIdentity.basis k.2)) := by
      funext i x; exact defect_apply g r s (z i) x _ _
    rw [repr]
    exact e
  have out (a : Component) := inverseTailFromBall ht hx adj hk μ
    (fun i => rawComponent (rawStep g r s θ solve seed (idx i)) a)
    (fun i => component (z i)) b Z E L hL (fun i j => regular i a j) (fun i j => tame i a j) m
  choose C hc bound using out
  refine ⟨∑ a, C a,Finset.sum_nonneg fun a _ => hc a,fun i a => ?_⟩
  exact (bound a i).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ a)) (pow_nonneg (zero_le_one.trans (ht i)) _))

/-- Apply the true geometric differential after the tail has been obtained.
The two ordinary low-order operator comparisons cost constants independent
of the cutoff and the stage. -/
theorem throughDifferential {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (θ : I → ℝ)
    (v : I → Raw) (off : I → X) (L : I → X →L[ℝ] Y)
    (M D : ℝ) (hm : 0 ≤ M) (hd : 0 ≤ D) (op : ∀ i, ‖L i‖ ≤ M)
    (compare : ∀ i, ‖off i‖ ≤ D*∑ a : Component,
      normAt 5 (rawComponent (v i) a - smooth (θ i) (rawComponent (v i) a)))
    (m : ℕ) (high : ∃ C : ℝ, 0 ≤ C ∧ ∀ i a,
      normAt 5 (rawComponent (v i) a - smooth (θ i) (rawComponent (v i) a)) ≤ C/(θ i)^m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖(L i) (off i)‖ ≤ K/(θ i)^m := by
  obtain ⟨C,hC,h⟩ := high
  refine ⟨M*(D*(Fintype.card Component)*C),by positivity, fun i => ?_⟩
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h i a)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at q
  have low := (compare i).trans (mul_le_mul_of_nonneg_left q hd)
  refine ((L i).le_opNorm _).trans ((mul_le_mul (op i) low (norm_nonneg _) hm).trans_eq ?_)
  ring

/-- The first virtual predecessor gives the same algebraic relation as at
every later stage, and the initial partial sum contains no frequencies. -/
def previous (t : ℝ) : ℕ → ℝ
  | 0 => t^(2/3:ℝ)
  | n+1 => NewtonGuard.cutoff t n

theorem previous_properties (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    1 ≤ previous t n ∧ (NewtonGuard.cutoff t n)^2=(previous t n)^3 ∧
    ∀ k, k < n → NewtonGuard.cutoff t k ≤ previous t n := by
  have mono : Monotone (NewtonGuard.cutoff t) := by
    apply monotone_nat_of_le_succ
    intro k
    have tk := NewtonGuard.cutoff_ge_one ht k
    change NewtonGuard.cutoff t k ≤ (NewtonGuard.cutoff t k)^(3/2:ℝ)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le tk (by norm_num : (1:ℝ) ≤ 3/2)
  cases n with
  | zero =>
    refine ⟨Real.one_le_rpow ht (by norm_num),?_,by omega⟩
    change t^2=(t^(2/3:ℝ))^3
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul (zero_le_one.trans ht),show (2/3:ℝ)*(3:ℕ)=2 by norm_num,
      Real.rpow_two]
  | succ n =>
    refine ⟨NewtonGuard.cutoff_ge_one ht n,?_,fun k h => mono (Nat.le_of_lt_succ h)⟩
    change ((NewtonGuard.cutoff t n)^(3/2:ℝ))^2=(NewtonGuard.cutoff t n)^3
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (zero_le_one.trans (NewtonGuard.cutoff_ge_one ht n)),
      show (3/2:ℝ)*(2:ℕ)=3 by norm_num]
    exact Real.rpow_natCast _ 3

#print axioms previous_properties
#print axioms throughDifferential
#print axioms uniformInverseTail
end
end Schlafli.ConcreteNewtonStage


