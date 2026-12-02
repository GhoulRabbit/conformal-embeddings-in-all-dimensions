import Schlafli.DifferentiatedGalerkinGuardedHigh
import Schlafli.NewtonGuardedOrbitFamily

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
theorem raw_high :
    ∃ η : ℝ,0<η ∧ ∀ {Ω : Set Vec} {g : ConcreteNewtonStage.Metric} {S R : ℝ}
    {F : Family Ω input g S R} {ρ M G H : ℝ}, ρ≤η → 0≤M → Estimates F ρ M G H →
    ∀ k,∃ B : ℝ,0≤B ∧ ∀ (i : Index F ρ M G H) q,
      normAt k (rawComponent (steps F M G H i.m i.θ i.n) q) ≤ B*i.prev^(k+9) := by
  obtain ⟨η,ep,run⟩ := high_from_fields
  exact ⟨η,ep,fun small hm est => run small hm est.issued est.regular est.high⟩

#print axioms raw_high
end
end Schlafli.NewtonGuardedOrbitFamily
