import Schlafli.NewtonGuardedOrbitIndex
import Schlafli.NewtonRealSeparated

namespace Schlafli.NewtonGuardedOrbitFamily
open ThreePolynomialSeed MetricDiagonalScales MetricSeedStartup NewtonStageCoefficientGrowth ConcreteNewtonStage
open NewtonTorusSmoothing NewtonFourierTail SeedFourierBallInverse NewtonFullField
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1200000

variable {Ω : Set Vec} {g : ConcreteNewtonStage.Metric} {S R : ℝ}

theorem Index.prev_le {F : Family Ω input g S R} {ρ M G H : ℝ} (i : Index F ρ M G H) : i.prev ≤ i.T := by
  have h : i.prev^2 ≤ i.T^2 := by rw [i.link]; exact pow_le_pow_right₀ i.prev_one (by decide)
  have t : 0 ≤ i.T := zero_le_one.trans (i.one _)
  nlinarith [i.prev_one]

def Index.error {F : Family Ω input g S R} {ρ M G H : ℝ} (i : Index F ρ M G H) :=
  ∑ p : Fin 3, ∑ q : Fin 3, normAt 3 (i.field p q)
theorem Index.error_nonneg {F : Family Ω input g S R} {ρ M G H : ℝ} (i : Index F ρ M G H) : 0 ≤ i.error :=
  Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => Real.sqrt_nonneg _))
theorem Index.le_error {F : Family Ω input g S R} {ρ M G H : ℝ} (i : Index F ρ M G H) (p q : Fin 3) :
    normAt 3 (i.field p q) ≤ i.error :=
  (Finset.single_le_sum (f:=fun l : Fin 3 => normAt 3 (i.field p l)) (fun l _ => Real.sqrt_nonneg _)
    (Finset.mem_univ q)).trans (Finset.single_le_sum (f:=fun k : Fin 3 => ∑ l,normAt 3 (i.field k l))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Finset.mem_univ p))

def Index.errorAt {F : Family Ω input g S R} {ρ M G H : ℝ} (i : Index F ρ M G H) (k : ℕ) :=
  ∑ p : Fin 3, ∑ q : Fin 3,normAt k (i.field p q)

/-- The same collection of actual chosen-solver records is used in every
bound, including the certificate selecting the next correction. -/
structure Estimates (F : Family Ω input g S R) (ρ M G H : ℝ) : Prop where
  issued : ∀ i : Index F ρ M G H, ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data
  smooth : ∀ (i : Index F ρ M G H) p q, ContDiffOn ℝ ∞ (i.data p q) SeeleyNewtonTorus.solveBall
  regular : ∀ (i : Index F ρ M G H) (p q : Fin 3) j, Summable (mass j (coeff (i.field p q)))
  physical : ∀ j : ℕ,∃ A : ℝ,0≤A ∧ ∀ (i : Index F ρ M G H) p q x, x∈input →
    ‖iteratedFDeriv ℝ j (i.data p q) x‖≤A*i.prev^j
  high : ∀ j : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ (i : Index F ρ M G H) p q,
    normAt (3+j) (i.field p q) ≤ A*i.prev^(j+3)
  separated : ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ l : ℕ, ∃ D : ℝ, 0≤D ∧
    ∀ (i : Index F ρ M G H) p q x,
    ‖iteratedFDeriv ℝ j (fun y => SeedFourierBallInverse.residual i.data y p q) x‖ ≤
      B*i.T^j*i.error+D/i.T^l

/-- Choose the guard and solver before the metric family, then all analysis
constants before a particular cutoff, member of that family, or step. -/
theorem assemble {extra : ℝ} (hExtra : 0<extra) :
    ∃ ρ M G H : ℝ, 0<ρ ∧ ρ≤extra ∧ 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ {Ω : Set Vec} {g : ConcreteNewtonStage.Metric} {S R : ℝ}, IsOpen Ω →
      (∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω) →
      (∀ x∈Ω,∀ i j,g x i j=g x j i) → ∀ F : Family Ω input g S R, Estimates F ρ M G H := by
  obtain ⟨α,hα,rough⟩ := NewtonMetricResidualGrowth.growth
  obtain ⟨β,M,G,H,hβ,hM,hG,hH,issue⟩ := ChosenOrbitGuard.issued
  let ρ := min extra (min α β)
  have ρα : ρ≤α := (min_le_right _ _).trans (min_le_left _ _)
  have ρβ : ρ≤β := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,M,G,H,lt_min hExtra (lt_min hα hβ),min_le_left _ _,hM,hG,hH,?_⟩
  intro Ω g S R op hg sym F
  have run (i : Index F ρ M G H) : ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data := by
    apply issue g (F.r i.m) (F.s i.m) i.θ i.n (i.hs.trans ρβ) (fun j _ => i.one j) (i.guard.trans_le ρβ)
      1 (by norm_num)
    · intro p q
      exact (hg p q).comp (contDiff_const_smul _).contDiffOn (fun x hx => F.maps i.m x (Metric.ball_subset_closedBall hx))
    · intro x hx
      exact sym _ (F.maps i.m x (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx)))
  obtain ⟨loc,phys,high⟩ := rough op hg F
  have matchData (i : Index F ρ M G H) : ∃ a : Sample α, a.s=F.s i.m ∧ a.scale=i.prev ∧ NewtonMetricResidualGrowth.residual F i.m a=i.data := by
    obtain ⟨a,sa,pa,za⟩ := i.represents ρα
    exact ⟨a,sa,pa,by unfold NewtonMetricResidualGrowth.residual Index.data; rw [sa,za]⟩
  have localD (i : Index F ρ M G H) (p q : Fin 3) : ContDiffOn ℝ ∞ (i.data p q) SeeleyNewtonTorus.solveBall := by
    obtain ⟨a,sa,_,e⟩ := matchData i
    rw [←e]; exact loc _ a sa p q
  have reg (i : Index F ρ M G H) (p q : Fin 3) (j : ℕ) : Summable (mass j (coeff (i.field p q))) :=
    source_energy i.data (r:=1/100) (by norm_num) (localD i) p q j
  have bound (j : ℕ) : ∃ A : ℝ,0≤A ∧ ∀ (i : Index F ρ M G H) p q,normAt (3+j) (i.field p q)≤A*i.prev^(j+3) := by
    obtain ⟨A,hA,b⟩ := high j
    refine ⟨A,hA,?_⟩
    intro i p q
    obtain ⟨a,sa,pa,ed⟩ := matchData i
    simpa only [ed,pa,Index.field] using b i.m a sa p q
  refine ⟨run,localD,reg,?_,bound,?_⟩
  · intro j
    obtain ⟨A,hA,b⟩ := phys j
    refine ⟨A,hA,?_⟩
    intro i p q x hx
    obtain ⟨a,sa,pa,ed⟩ := matchData i
    simpa only [ed,pa] using b i.m a sa p q x hx
  · intro j
    let J := Index F ρ M G H × (Fin 3 × Fin 3)
    let f (p : J) := p.1.field p.2.1 p.2.2
    have hi (j : ℕ) := bound j
    obtain ⟨B,hB,b⟩ := NewtonResidualScale.real_separated (I:=J) (fun z => z.1.T) (fun z => z.1.prev) f 3
      (fun z => z.1.one _) (fun z => z.1.prev_one) (fun z => z.1.link)
      (fun z k => reg _ _ _ k) (fun k => by obtain ⟨A,hA,bd⟩ := hi k; exact ⟨A,hA,fun z => bd _ _ _⟩) j
    refine ⟨B,hB,?_⟩
    intro l
    obtain ⟨D,hD,bd⟩ := b l
    refine ⟨D,hD,?_⟩
    intro i p q x
    exact (bd (i,p,q) x).trans (add_le_add_right (mul_le_mul_of_nonneg_left (i.le_error p q)
      (mul_nonneg hB (pow_nonneg (zero_le_one.trans (i.one _)) _))) _)

theorem Estimates.error_mono {F : Family Ω input g S R} {ρ M G H : ℝ} (e : Estimates F ρ M G H)
    (i : Index F ρ M G H) {a b : ℕ} (hab : a≤b) : i.errorAt a ≤ i.errorAt b := by
  apply Finset.sum_le_sum; intro p _
  apply Finset.sum_le_sum; intro q _
  apply Real.sqrt_le_sqrt
  apply (e.regular i p q a).tsum_le_tsum _ (e.regular i p q b)
  intro u
  have ho : 1≤weight u := by unfold weight; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  unfold mass
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (zero_le_one.trans ho) _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ho hab) (norm_nonneg _)) 2

theorem Estimates.separatedAt {F : Family Ω input g S R} {ρ M G H : ℝ} (e : Estimates F ρ M G H)
    (k : ℕ) (hk : 3≤k) (j : ℕ) : ∃ B : ℝ, 0≤B ∧ ∀ l : ℕ, ∃ D : ℝ, 0≤D ∧
    ∀ (i : Index F ρ M G H) p q x,
    ‖iteratedFDeriv ℝ j (fun y => SeedFourierBallInverse.residual i.data y p q) x‖ ≤
      B*i.T^j*i.errorAt k+D/i.T^l := by
  obtain ⟨B,hB,bd⟩ := e.separated j
  refine ⟨B,hB,?_⟩
  intro l; obtain ⟨D,hD,h⟩ := bd l
  exact ⟨D,hD,fun i p q x => (h i p q x).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (e.error_mono i hk) (mul_nonneg hB (pow_nonneg (zero_le_one.trans (i.one _)) _))) _)⟩

#print axioms Estimates.separatedAt
#print axioms assemble
end
end Schlafli.NewtonGuardedOrbitFamily
