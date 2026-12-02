import Schlafli.ChosenMeasuredRaw
import Schlafli.NewtonGuardedOrbitFamily

namespace Schlafli.ChosenGuardedRawLow
open NewtonGuardedOrbitFamily NewtonStageCoefficientGrowth MetricDiagonalScales ConcreteNewtonStage
open NewtonTorusSmoothing ChosenMeasuredRaw PhysicalNewtonResidual MovingMetricIdentity
open scoped ContDiff
noncomputable section

/-- The bound holds for an actual selected Newton step, including the very
first one, over every cutoff family and every admissible metric. -/
theorem index_low : ∃ η : ℝ,0<η ∧ ∀ (M G H : ℝ),0≤M →
    ∃ B : ℝ,0≤B ∧ ∀ {Ω g S R} (F : Family Ω input g S R) {ρ : ℝ}, ρ≤η →
    ∀ i : Index F ρ M G H,
    (∀ p q, ContDiffOn ℝ ∞ (i.data p q) SeeleyNewtonTorus.solveBall) →
    ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data → ∀ q,
      normAt 0 (rawComponent (steps F M G H i.m i.θ i.n) q) ≤ B*i.errorAt 6 := by
  obtain ⟨η,hη,ub⟩ := raw_low
  refine ⟨η,hη,fun M G H hm => ?_⟩
  obtain ⟨B,bn,bd⟩ := ub M G H hm
  refine ⟨B,bn,?_⟩
  intro Ω g S R F ρ hρ i hg issued q
  obtain ⟨a,hs,_,ha⟩ := i.represents hρ
  have e : a.Z=fun x => (actualJet (F.s i.m) i.z.1 i.z.2.1 x,i.z.2.2 x) := by
    rw [←hs,←ha]; rfl
  have z := ChosenOrbitSolver.state_smooth g (F.r i.m) (F.s i.m) i.θ (solver (F.s i.m) M G H) i.n
  let f : Frame η := ⟨a,F.s i.m,i.z,i.data,e,z.1.contDiffOn,z.2.1.contDiffOn,z.2.2.contDiffOn,hg⟩
  exact bd f issued q

/-- An optional upper bound supplied by the high-order estimates may be
imposed before the guard radius is chosen. The selector and the H⁰ norm
constant are then uniform over all subsequent metrics and stage indices. -/
theorem prepare {extra : ℝ} (ep : 0<extra) :
    ∃ ρ M G H A : ℝ, 0<ρ ∧ ρ≤extra ∧ ρ≤1 ∧ 0≤M ∧ 0≤G ∧ 0≤H ∧ 0≤A ∧
    ∀ {Ω : Set ThreePolynomialSeed.Vec} {g : ConcreteNewtonStage.Metric} {S R : ℝ}, IsOpen Ω →
      (∀ i j,ContDiffOn ℝ MetricSeedStartup.InfOrder (fun x => g x i j) Ω) →
      (∀ x∈Ω,∀ i j,g x i j=g x j i) → ∀ F : Family Ω input g S R,
      Estimates F ρ M G H ∧ ∀ (i : Index F ρ M G H) q,
        normAt 0 (rawComponent (steps F M G H i.m i.θ i.n) q) ≤ A*i.errorAt 6 := by
  obtain ⟨η,hη,low⟩ := index_low
  obtain ⟨ρ,M,G,H,hρ,cap,hm,hg,hh,read⟩ := assemble (lt_min ep (lt_min hη zero_lt_one))
  obtain ⟨A,an,bd⟩ := low M G H hm
  have bound := cap.trans (min_le_right _ _)
  have small := bound.trans (min_le_left _ _)
  refine ⟨ρ,M,G,H,A,hρ,cap.trans (min_le_left _ _),bound.trans (min_le_right _ _),hm,hg,hh,an,?_⟩
  intro Ω g S R openΩ gm sym F
  have est := read openΩ gm sym F
  exact ⟨est,fun i => bd F small i (est.smooth i) (est.issued i)⟩

#print axioms index_low
#print axioms prepare
end
end Schlafli.ChosenGuardedRawLow
