import Schlafli.PhysicalChartInverse
import Schlafli.DifferentiatedGalerkinChosen
import Schlafli.FourierSeedBackground

namespace Schlafli.SeedBallTrace
open Set ParameterVariation ThreePolynomialSeed ThreeParameterMap RealCauchyRightInverse
open PhysicalBallInverse TorusCauchyRightInverse ThreeMovingPencil MovingMetricIdentity
open PhysicalGalerkin ThreeMovingGeometry GramTimeJetControl CauchyToMetric MovingEvolution
open PeriodicGeometricExtension PhysicalChartExtension FourierSeedTube FourierRawJetBounds
open FourierSeedBackground
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxRecDepth 650
set_option maxHeartbeats 850000

abbrev smallBall := Metric.ball (0:ParameterVariation.T) (1/128)
abbrev inputBall := Metric.ball (0:ParameterVariation.T) (1/2)

def correction (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) (V : Comps→UnitSlab) :=
  state s u v (realSolution (TorusCauchyRightInverse.shift (readSlab V) TorusCauchyRightInverse.center))
    (PhysicalRightInverse.datum s w e)

structure Solution (M G H s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) where
  regular : Regular s (1/2) u v w e
  V : Comps→UnitSlab
  ζ : SmoothGalerkinLimit.Index → SmoothGalerkinLimit.Trace 0 1
  trace : TraceOf (physicalExtension (by norm_num) u v w e regular) V ζ
  cert : DifferentiatedGalerkinChosen.Certificate (by norm_num : (0:ℝ)≤1)
    (A (physicalExtension (by norm_num) u v w e regular))
    (B (physicalExtension (by norm_num) u v w e regular)) (f (physicalExtension (by norm_num) u v w e regular))
    (81/1600) M G H ζ
  smooth : ∀ i, ContDiffOn ℝ Inf (fun x => correction s u v w e V x i) smallBall
  derivative : ∀ x∈smallBall, ∀ p q:T,
    let b := correction s u v w e V
    HasDerivAt (fun τ:ℝ => ThreeParameterMap.reducedMap s
        (fun y => u y+τ • hor (b y)) (fun y => v y+τ • vert (b y))
        (fun y => w y+τ*(-2*(1+s*w y)*b y (.inr 2))) x p q)
        (∑ i,∑ j,e x i j*p i*q j) 0

theorem trace_certificate {M G H : ℝ} {E : Extension} {V : Comps→UnitSlab} {ζ}
    (h : TraceOf E V ζ) (q : Sharp M G H E V) :
    DifferentiatedGalerkinChosen.Certificate (by norm_num : (0:ℝ)≤1) (A E) (B E) (f E) (81/1600) M G H ζ := by
  obtain ⟨rfl,rapid,initial,eq⟩ := h
  exact ⟨rapid,eq,q⟩

/-- A fixed neighborhood in raw jet space works everywhere on the larger
physical input ball, before any choice of a Newton forcing. -/
theorem open_tube : ∃ ε:ℝ, 0<ε ∧ ∀ x∈inputBall, ∀ Z : Jet, ‖Z-rawSeed x‖≤ε →
    2<(pivot Z).det ∧ 4<(ThreeMovingPencil.time Z).det := by
  let I := rawSeed '' Metric.closedBall (0:T) (1/2)
  have hI : IsCompact I := (isCompact_closedBall _ _).image seed_smooth.continuous
  obtain ⟨ε,hε,openE⟩ := hI.exists_cthickening_subset_open
    isOpen_interior (fun _ ⟨x,_,e⟩ => e ▸ seed_inside x)
  refine ⟨ε,hε,?_⟩
  intro x hx Z hZ
  change Z∈ {z : Jet | 2<(pivot z).det ∧ 4<(ThreeMovingPencil.time z).det}
  exact interior_subset (openE (Metric.mem_cthickening_of_dist_le _ _ _ _
    ⟨x,Metric.ball_subset_closedBall hx,rfl⟩ (by simpa only [dist_eq_norm] using hZ)))

/-- The selector uses the specified actual tangential and normal perturbations,
and retains the Fourier trace certificate independently of every later choice
of majorants. -/
theorem with_backgrounds (CB : ℝ) (hCB : 0≤CB) (K : Set (JetsT 4)) (compactK : IsCompact K) :
    ∃ ε M G H : ℝ, 0<ε ∧ 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (s : ℝ) (_ : |s|≤ε) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3),
    (∀ i, Bound 7 ε (fun p => u p i)) → (∀ i, Bound 7 ε (fun p => v p i)) →
    ContDiffOn ℝ Inf w inputBall → (∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) inputBall) →
    (∀ x∈smallBall, ∀ i j, e x i j=e x j i) → (∀ x∈inputBall, 0<1+s*w x) →
    ∀ g : UniformJetEvolution.Background 0 1 (rawSeed 0) K CB,
      g.D=actualPrincipal s (cubic+u) (seedNormal+v) → g.E=actualLower s (cubic+u) (seedNormal+v) →
      Nonempty (Solution M G H s (cubic+u) (seedNormal+v) w e) := by
  obtain ⟨ε,hε,tube⟩ := open_tube
  obtain ⟨M,G,H,hm,hg,hh,run⟩ := PhysicalChartInverse.solve_with_trace (rawSeed 0) (MovingSeedJet.seed_good 0) K compactK CB hCB
  refine ⟨ε,M,G,H,hε,hm,hg,hh,?_⟩
  intro s hs u v w e hu hv hw he es pos g ed ee
  have hu' := (assemble_pi hε.le hu).smooth
  have hv' := (assemble_pi hε.le hv).smooth
  have eq := actual_add s cubic u seedNormal v cubic_smooth hu' normal_smooth hv'
  have tiny := actual_bound 5 hε.le hs u v hu hv
  have guard (x) (hx : x∈inputBall) := tube x hx (actualJet s (cubic+u) (seedNormal+v) x) (by
    rw [eq x]
    change ‖rawSeed x + actualJet s u v x-rawSeed x‖≤ε
    rw [add_sub_cancel_left]; simpa using tiny.size 0 (by decide) x)
  obtain ⟨V,sm,dv,sharp,ζ,trace⟩ := run s (1/128) (1/2) (by norm_num) (by norm_num) (by norm_num)
    _ _ w e g ed ee ((cubic_smooth.add hu').contDiffOn) ((normal_smooth.add hv').contDiffOn)
    hw he es pos (fun x hx => (guard x hx).1) (fun x hx => (guard x hx).2)
  exact ⟨⟨_,V,ζ,trace,trace_certificate trace sharp,sm,dv⟩⟩

#print axioms with_backgrounds
end
end Schlafli.SeedBallTrace
