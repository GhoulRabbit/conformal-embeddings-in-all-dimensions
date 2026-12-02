import Schlafli.PhysicalBallInverse
import Schlafli.PhysicalStageReconstruction
import Schlafli.SeedBallTrace

namespace Schlafli.ChosenTraceGeometry
open Set PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open SmoothGalerkinLimitJets SmoothGalerkinLimitSpectral SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical
open GlobalPeriodicBounds PhysicalBallInverse DifferentiatedGalerkinLimit DifferentiatedGalerkinData
open RealCauchyRightInverse TorusCauchyRightInverse ParameterVariation MovingEvolution MovingMetricIdentity
open ThreeMovingPencil CauchyToMetric SpatialJetSmooth SpatialJetCalculus
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 750000

/-- Joint regularity of the previously selected trace follows from its true
equation for the smooth periodic data, without re-selecting a solution. -/
theorem joint (E : Extension) {V ζ} (h : TraceOf E V ζ) :
    ∀ i, smooth (by norm_num : (0:ℝ)≤1) ∞ (jets (fun k => ζ (i,k))) := by
  have ab : (0:ℝ)≤1 := by norm_num
  obtain ⟨rfl,rapid,_,eq⟩ := h
  obtain ⟨P,F,data⟩ := at_order 0 1 ab E.principal E.lower E.forcing
  apply PhysicalSmoothPDE.smooth_of_physical_pde ab (A E) (B E) (f E) (fun m => P (m+3)) (fun m => F (m+3)) _
    (fun j i l => GlobalPeriodicInput.regular 0 1 ab _ (E.principal j i l).smooth [])
    (fun i l => GlobalPeriodicInput.regular 0 1 ab _ (E.lower i l).smooth [])
    (fun i => GlobalPeriodicInput.regular 0 1 ab _ (E.forcing i).smooth []) ζ rapid eq
  intro m _ t
  have hd := data (m+3) t t.property
  have hq : DataAt m (first ab (A E) t) (lower ab (B E) t) (src ab (f E) t) (P (m+3)) (F (m+3)) :=
    ⟨hd.matrices,hd.lower,hd.forcing⟩
  change DataAt m (fun j i l => (A E j i l).curry (projIcc 0 1 ab t.val))
    (fun i l => (B E i l).curry (projIcc 0 1 ab t.val)) (fun i => (f E i).curry (projIcc 0 1 ab t.val)) _ _ at hq
  rwa [projIcc_of_mem ab t.property] at hq

theorem chosen_solution (E : Extension) {V ζ} (h : TraceOf E V ζ) :
    realSolution (TorusCauchyRightInverse.shift (readSlab V) TorusCauchyRightInverse.center)=
    PhysicalStageReconstruction.solution (fun i => jets (fun k => ζ (i,k))) := by
  rw [h.reconstruction]; rfl

/-- The chosen six components extend smoothly through the boundary of the
Newton box. Symmetry of the prescribed right hand side is needed only for its
metric identity, so no symmetry off the target box is required here. -/
theorem near_smooth {M G H s} {u : T→T} {v : T→N} {w : T→ℝ} {e : T→J3}
    (b : SeedBallTrace.Solution M G H s u v w e) {R : ℝ} (hr : R≤1/6)
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 R)) (hv : ContDiffOn ℝ ∞ v (Metric.ball 0 R))
    (hw : ContDiffOn ℝ ∞ w (Metric.ball 0 R)) (he : ∀ i, ContDiffOn ℝ ∞ (fun x => e x i i) (Metric.ball 0 R))
    (pos : ∀ x∈Metric.ball 0 R, 0<1+s*w x) (hp : ∀ x∈Metric.ball 0 R, 2<(pivot (actualJet s u v x)).det) (i) :
    ContDiffOn ℝ ∞ (fun x => SeedBallTrace.correction s u v w e b.V x i) (Metric.ball 0 R) := by
  let Ω := Metric.ball (0:T) R
  let U := fun j => jets (fun k => b.ζ (j,k))
  have sm := joint _ b.trace
  have read : ContDiffOn ℝ ∞ (readSlab b.V) (region 0 1) := by
    rw [b.trace.reconstruction]
    exact contDiffOn_pi.mpr (fun j => sm j [])
  let L := RealCauchyRightInverse.spacetime.comp MovingSection.coords
  have arg : ContDiff ℝ ∞ (fun x : T => L x+TorusCauchyRightInverse.center) := L.contDiff.add contDiff_const
  have maps : MapsTo (fun x : T => L x+TorusCauchyRightInverse.center) Ω (region 0 1) :=
    fun _ hx => ⟨(centered_ball hr hx).1,mem_univ _⟩
  have real := (RealCauchyRightInverse.reVec.contDiff.comp_contDiffOn (read.comp arg.contDiffOn maps))
  apply PhysicalRightInverse.smooth_state_on Metric.isOpen_ball hu hv real _ hp i
  exact fun j => (he j).div (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hw)))
    (fun x hx => mul_ne_zero (by norm_num) (pos x hx).ne')

#print axioms near_smooth
#print axioms joint
end
end Schlafli.ChosenTraceGeometry
