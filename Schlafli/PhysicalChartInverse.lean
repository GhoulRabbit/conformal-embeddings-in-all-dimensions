import Schlafli.GeometricInputRegularity
import Schlafli.PhysicalChartExtension
import Schlafli.PhysicalBallSharpActual

namespace Schlafli.PhysicalChartInverse
open Set ParameterVariation RealCauchyRightInverse PeriodicGeometricExtension PhysicalChartExtension
open PhysicalBallInverse TorusCauchyRightInverse ThreeMovingPencil MovingMetricIdentity
open PhysicalGalerkin ThreeMovingGeometry GramTimeJetControl CauchyToMetric MovingEvolution
open scoped ContDiff
noncomputable section
set_option maxRecDepth 650
set_option maxHeartbeats 600000

/-- Every admissible background coming from the real coefficients gives an
actual six-component correction on the original ball. The time and space
coordinates and all periodic source and coefficient extensions are fixed here.
The same constants apply throughout the entire background class. -/
theorem solve_with_trace (z : Jet) (hz : Good z) (K : Set (JetsT 4)) (hK : IsCompact K) (CB : ℝ) (hCB : 0≤CB) :
    ∃ M G H : ℝ, 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (s r R : ℝ) (hr : 0<r) (small : r≤1/100) (large : 1/3<R)
      (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
      (bg : UniformJetEvolution.Background 0 1 z K CB),
    bg.D=actualPrincipal s u v → bg.E=actualLower s u v →
    ∀ (hu : ContDiffOn ℝ Inf u (Metric.ball 0 R)) (hv : ContDiffOn ℝ Inf v (Metric.ball 0 R))
      (hw : ContDiffOn ℝ Inf w (Metric.ball 0 R))
      (he : ∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) (Metric.ball 0 R))
      (es : ∀ x∈Metric.ball 0 r, ∀ i j, e x i j=e x j i)
      (pos : ∀ x∈Metric.ball 0 R,0<1+s*w x)
      (hp : ∀ x∈Metric.ball 0 R,2<(pivot (actualJet s u v x)).det)
      (ht : ∀ x∈Metric.ball 0 R,4<(ThreeMovingPencil.time (actualJet s u v x)).det),
    ∃ V : Comps→UnitSlab,
      let b := state s u v (realSolution (TorusCauchyRightInverse.shift (readSlab V) TorusCauchyRightInverse.center)) (PhysicalRightInverse.datum s w e)
      (∀ i, ContDiffOn ℝ Inf (fun x => b x i) (Metric.ball 0 r)) ∧
      (∀ x∈Metric.ball 0 r, ∀ p q:T, HasDerivAt (fun τ:ℝ => ThreeParameterMap.reducedMap s
        (fun y => u y+τ • hor (b y)) (fun y => v y+τ • vert (b y))
        (fun y => w y+τ * (-2*(1+s*w y)*b y (.inr 2))) x p q)
        (∑ i,∑ j,e x i j*p i*q j) 0) ∧
      Sharp M G H (physicalExtension large u v w e (GeometricInputRegularity.regular u v w e hu hv hw he pos hp ht)) V ∧
      ∃ ζ, TraceOf (physicalExtension large u v w e (GeometricInputRegularity.regular u v w e hu hv hw he pos hp ht)) V ζ := by
  obtain ⟨M,G,H,hM,hG,hH,out⟩ := PhysicalBallInverse.right_inverse_with_trace z hz K hK CB hCB
  refine ⟨M,G,H,hM,hG,hH,?_⟩
  intro s r R hr small large u v w e bg ed ee hu hv hw he es pos hp ht
  let h := GeometricInputRegularity.regular u v w e hu hv hw he pos hp ht
  have sub : Metric.ball (0:T) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball (by linarith)
  have cd : ∀ t j i l, Continuous (fun p => actualPrincipal s u v t j p i l) := by
    rw [←ed]; exact bg.cd
  have ce : ∀ t i l, Continuous (fun p => actualLower s u v t p i l) := by
    rw [←ee]; exact bg.ce
  apply out bg (physicalExtension large u v w e h) _ _ s r hr
    (small.trans (by norm_num)) u v w e (hu.mono sub) (hv.mono sub) (hw.mono sub) (fun i j => (he i j).mono sub) es
    (fun x hx => pos x (sub hx)) (fun x hx => hp x (sub hx)) (fun x hx => ht x (sub hx)) (physical_matches large small u v w e h)
  · intro t ht d
    rw [principal_read large u v w e h t ht d (cd t d)]
    funext i l; ext p
    change (actualPrincipal s u v t d (PhysicalCoefficientBridge.spaceEquiv p) i l:ℂ)=
      (bg.D t d (PhysicalCoefficientBridge.spaceEquiv p) i l:ℂ)
    rw [ed]
  · intro t ht
    rw [lower_read large u v w e h t ht (ce t)]
    funext i l; ext p
    change (actualLower s u v t (PhysicalCoefficientBridge.spaceEquiv p) i l:ℂ)=
      (bg.E t (PhysicalCoefficientBridge.spaceEquiv p) i l:ℂ)
    rw [ee]

theorem solve (z : Jet) (hz : Good z) (K : Set (JetsT 4)) (hK : IsCompact K) (CB : ℝ) (hCB : 0≤CB) :
    ∃ M G H : ℝ, 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (s r R : ℝ) (hr : 0<r) (small : r≤1/100) (large : 1/3<R)
      (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
      (bg : UniformJetEvolution.Background 0 1 z K CB),
    bg.D=actualPrincipal s u v → bg.E=actualLower s u v →
    ∀ (hu : ContDiffOn ℝ Inf u (Metric.ball 0 R)) (hv : ContDiffOn ℝ Inf v (Metric.ball 0 R))
      (hw : ContDiffOn ℝ Inf w (Metric.ball 0 R))
      (he : ∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) (Metric.ball 0 R))
      (es : ∀ x∈Metric.ball 0 r, ∀ i j, e x i j=e x j i)
      (pos : ∀ x∈Metric.ball 0 R,0<1+s*w x)
      (hp : ∀ x∈Metric.ball 0 R,2<(pivot (actualJet s u v x)).det)
      (ht : ∀ x∈Metric.ball 0 R,4<(ThreeMovingPencil.time (actualJet s u v x)).det),
    ∃ V : Comps→UnitSlab,
      let b := state s u v (realSolution (TorusCauchyRightInverse.shift (readSlab V) TorusCauchyRightInverse.center)) (PhysicalRightInverse.datum s w e)
      (∀ i, ContDiffOn ℝ Inf (fun x => b x i) (Metric.ball 0 r)) ∧
      (∀ x∈Metric.ball 0 r, ∀ p q:T, HasDerivAt (fun τ:ℝ => ThreeParameterMap.reducedMap s
        (fun y => u y+τ • hor (b y)) (fun y => v y+τ • vert (b y))
        (fun y => w y+τ * (-2*(1+s*w y)*b y (.inr 2))) x p q)
        (∑ i,∑ j,e x i j*p i*q j) 0) ∧
      Sharp M G H (physicalExtension large u v w e (GeometricInputRegularity.regular u v w e hu hv hw he pos hp ht)) V := by
  obtain ⟨M,G,H,hm,hg,hh,out⟩ := solve_with_trace z hz K hK CB hCB
  refine ⟨M,G,H,hm,hg,hh,?_⟩
  intro s r R hr small large u v w e bg ed ee hu hv hw he es pos hp ht
  obtain ⟨V,sm,var,sharp,_⟩ := out s r R hr small large u v w e bg ed ee hu hv hw he es pos hp ht
  exact ⟨V,sm,var,sharp⟩

#print axioms solve_with_trace
#print axioms solve
end
end Schlafli.PhysicalChartInverse
