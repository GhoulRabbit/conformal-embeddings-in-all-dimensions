import Schlafli.DifferentiatedGalerkinRawHigh
import Schlafli.NewtonGuardedOrbitIndex

namespace Schlafli.NewtonGuardedOrbitFamily
open Set ThreePolynomialSeed MetricDiagonalScales MetricSeedStartup NewtonStageCoefficientGrowth ConcreteNewtonStage
open NewtonTorusSmoothing NewtonFourierTail NewtonMetricResidualGrowth ChosenComponentNorm
open scoped ContDiff
noncomputable section
set_option maxRecDepth 2500
set_option maxHeartbeats 1150000

/-- Absolute high estimates on the actual correction of every guarded orbit stage.
The preceding cutoff is used also at the initial stage, using its exact virtual
predecessor. All constants for each order precede every choice of stage and
scale, and the additive Sobolev loss is nine at every order. -/
theorem high_from_fields :
    ∃ η : ℝ,0<η ∧ ∀ {Ω : Set Vec} {g : ConcreteNewtonStage.Metric} {S R : ℝ}
    {F : Family Ω input g S R} {ρ M G H : ℝ}, ρ≤η → 0≤M →
    (∀ i : Index F ρ M G H, ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data) →
    (∀ (i : Index F ρ M G H) p q j,Summable (mass j (coeff (i.field p q)))) →
    (∀ j, ∃ A : ℝ,0≤A ∧ ∀ (i : Index F ρ M G H) p q,normAt (3+j) (i.field p q)≤A*i.prev^(j+3)) →
    ∀ k,∃ B : ℝ,0≤B ∧ ∀ (i : Index F ρ M G H) q,
      normAt k (rawComponent (steps F M G H i.m i.θ i.n) q) ≤ B*i.prev^(k+9) := by
  obtain ⟨η,ep,run⟩ := DifferentiatedGalerkinRawHigh.actual
  refine ⟨η,ep,?_⟩
  intro Ω g S R F ρ M G H small hm issued reg norm
  let I := Index F ρ M G H
  choose σ scale prev state using fun i : I => i.represents small
  have repr (i : I) : (σ i).Z=fun x => (MovingMetricIdentity.actualJet (F.s i.m) i.z.1 i.z.2.1 x,i.z.2.2 x) := by
    have idn : (σ i).Z=fun x => (MovingMetricIdentity.actualJet (σ i).s (SampleState (σ i)).1 (SampleState (σ i)).2.1 x,
      (SampleState (σ i)).2.2 x) := rfl
    rw [scale i,state i] at idn;exact idn
  have sm (i : I) := ChosenOrbitSolver.state_smooth g (F.r i.m) (F.s i.m) i.θ (solver (F.s i.m) M G H) i.n
  have high := run σ (fun i => i.prev) (fun i => F.s i.m) prev (fun i => i.z) (fun i => i.data)
    repr (fun i => (sm i).1) (fun i => (sm i).2.1) (fun i => (sm i).2.2) hm issued reg 3 norm
  intro k
  obtain ⟨B,bn,b⟩ := high k
  exact ⟨B,bn,fun i q => by simpa only [Nat.add_assoc] using b i q⟩

#print axioms high_from_fields
end
end Schlafli.NewtonGuardedOrbitFamily

