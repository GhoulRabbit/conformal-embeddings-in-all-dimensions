import Schlafli.PhysicalSmoothSobolev
import Schlafli.UniformJetEvolution
import Schlafli.TorusCauchyRightInverse
import Schlafli.GlobalPeriodicBounds

namespace Schlafli.PhysicalBallInverse
open Set Filter PhysicalGalerkin ThreeMovingPencil ThreeMovingGeometry GeometricFourierControl
open FrequencyGain GeometricSymbolEnergy SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitPhysical SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open DifferentiatedGalerkinLimit TorusEvolutionEnergy GramPhysicalTime
open GramPhysicalRegularity GramPhysicalPerturbation GeometricGramAngular GramTimeJetControl
open GeometricClassicalJetEvolution ThreePolynomialEnergy FourierCoupling FiniteHilbertEnergy
open GeometricTimeEnergy DifferentiatedGalerkinClosed ActualTorusStability PhysicalCutoffSequence
open MovingEvolution ParameterVariation MovingMetricIdentity CauchyToMetric RealCauchyRightInverse TorusCauchyRightInverse
open DifferentiatedGalerkinTame DifferentiatedGalerkinSobolev DifferentiatedGalerkinTimeIntegral DifferentiatedGalerkinSharpBounds
open GlobalPeriodicBounds
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2000000

private theorem one_pos : (0:ℝ)<1 := by norm_num

structure Extension where
  principal : Fin 2 → Comps → Comps → Datum
  lower : Comps → Comps → Datum
  forcing : Comps → Datum

def A (x : Extension) (d i j) := slab (x.principal d i j) 0 1
def B (x : Extension) (i j) := slab (x.lower i j) 0 1
def f (x : Extension) (i) := slab (x.forcing i) 0 1

/-- Matching is checked only where the metric variation on the input ball is requested. -/
structure Matches (E : Extension) (s R : ℝ) (u : T → T) (v : T → N) (w : T → ℝ)
    (e : T → J3) : Prop where
  ax : ∀ x ∈ Metric.ball 0 R, ∀ i j, readSlab (A E 0 i) (observation x+TorusCauchyRightInverse.center) j =
    (ThreeMovingPencil.normalized (actualJet s u v x) (1,0) i j : ℂ)
  ay : ∀ x ∈ Metric.ball 0 R, ∀ i j, readSlab (A E 1 i) (observation x+TorusCauchyRightInverse.center) j =
    (ThreeMovingPencil.normalized (actualJet s u v x) (0,1) i j : ℂ)
  low : ∀ x ∈ Metric.ball 0 R, ∀ i j, readSlab (B E i) (observation x+TorusCauchyRightInverse.center) j =
    (zeroth (actualJet s u v x) i j : ℂ)
  src : ∀ x ∈ Metric.ball 0 R, ∀ i, readSlab (f E) (observation x+TorusCauchyRightInverse.center) i =
    (source (actualJet s u v x) (PhysicalRightInverse.datum s w e x) i : ℂ)

def Sharp (M G H : ℝ) (E : Extension) (V : Comps → UnitSlab) : Prop :=
  ∀ (d : ℕ) (low E₃ F₃ : ℝ) (Em Fm : ℝ → ℝ), ContinuousOn Em (Icc 0 1) → ContinuousOn Fm (Icc 0 1) → 0≤low →
    (∀ r∈Icc (0:ℝ) 1, Summable (weighted 1 (envelope (first one_pos.le (A E) r) (DifferentiatedGalerkinLimit.lower one_pos.le (B E) r))) ∧
      (moment 1 (first one_pos.le (A E) r) (DifferentiatedGalerkinLimit.lower one_pos.le (B E) r))^2≤low) →
    (∀ r∈Icc (0:ℝ) 1, Spectrum 3 (first one_pos.le (A E) r) (DifferentiatedGalerkinLimit.lower one_pos.le (B E) r) (src one_pos.le (f E) r) E₃ F₃) →
    (∀ r∈Icc (0:ℝ) 1, Spectrum (d+1) (first one_pos.le (A E) r) (DifferentiatedGalerkinLimit.lower one_pos.le (B E) r) (src one_pos.le (f E) r) (Em r) (Fm r)) →
    ∀ i t, t∈Icc (0:ℝ) 1 → Summable (smass (d+1) (slice one_pos.le (V i) t)) ∧
      (81/1600:ℝ)*normSq (d+1) (slice one_pos.le (V i) t) ≤
        integralBound 0 1 (81/1600) M G H low E₃ F₃ d Em Fm t

/-- The same chosen Fourier trace can be used for every subsequent quantitative
estimate, with its physical reconstruction and its actual time equation. -/
structure TraceOf (E : Extension) (V : Comps→UnitSlab)
    (ζ : SmoothGalerkinLimit.Index → SmoothGalerkinLimit.Trace 0 1) : Prop where
  reconstruction : V=fun i => SmoothGalerkinLimit.field (fun k => ζ (i,k)) (fun _ => 1)
  rapid : ∀ i, SmoothGalerkinLimitSpectral.Rapid (fun k => ζ (i,k))
  initial : ∀ i, slice one_pos.le (V i) 0=0
  equation : ∀ i t, t∈Icc (0:ℝ) 1 → HasDerivWithinAt (slice one_pos.le (V i))
    (slice one_pos.le (SmoothGalerkinLimitSolution.Rhs (A E) (B E) (f E) V
      (fun j i => SmoothGalerkinLimit.field (fun k => ζ (i,k)) (fun k => mult k j)) i) t) (Icc 0 1) t

/-- A fixed ball and a neighborhood of a fixed good frozen jet share energy
constants. Given only smooth extended inputs, the coefficient matching and geometric
nondegeneracy, construct the auxiliary evolution and its smooth six-component
right inverse of the linearized metric operator on the entire original ball. -/
theorem right_inverse_with_trace (z : Jet) (hz : Good z) (K : Set (JetsT 4)) (hK : IsCompact K) (CB : ℝ) (hCB : 0≤CB) :
    ∃ M G H : ℝ, 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (bg : UniformJetEvolution.Background 0 1 z K CB) (E : Extension),
    (∀ t∈Icc (0:ℝ) 1, ∀ j, first one_pos.le (A E) t j=realBlock (bg.D t j) (bg.cd t j)) →
    (∀ t∈Icc (0:ℝ) 1, DifferentiatedGalerkinLimit.lower one_pos.le (B E) t=realBlock (bg.E t) (bg.ce t)) →
    ∀ (s R : ℝ), 0<R → R≤1/6 → ∀ (u : T → T) (v : T → N) (w : T → ℝ) (e : T → J3),
    ContDiffOn ℝ Inf u (Metric.ball 0 R) → ContDiffOn ℝ Inf v (Metric.ball 0 R) →
    ContDiffOn ℝ Inf w (Metric.ball 0 R) → (∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) (Metric.ball 0 R)) →
    (∀ x ∈ Metric.ball 0 R, ∀ i j,e x i j=e x j i) → (∀ x ∈ Metric.ball 0 R, 0<1+s*w x) →
    (∀ x ∈ Metric.ball 0 R, 2<(pivot (actualJet s u v x)).det) →
    (∀ x ∈ Metric.ball 0 R, 4<(ThreeMovingPencil.time (actualJet s u v x)).det) →
    Matches E s R u v w e →
    ∃ V : Comps → UnitSlab,
      let b := state s u v (realSolution (TorusCauchyRightInverse.shift (readSlab V) TorusCauchyRightInverse.center)) (PhysicalRightInverse.datum s w e)
      (∀ i, ContDiffOn ℝ Inf (fun x => b x i) (Metric.ball 0 R)) ∧
      (∀ x ∈ Metric.ball 0 R, ∀ p q : T,
        HasDerivAt (fun τ : ℝ => ThreeParameterMap.reducedMap s
          (fun y => u y+τ • hor (b y)) (fun y => v y+τ • vert (b y))
          (fun y => w y+τ*(-2*(1+s*w y)*b y (.inr 2))) x p q)
          (∑ i, ∑ j, e x i j*p i*q j) 0) ∧
      Sharp M G H E V ∧ ∃ ζ, TraceOf E V ζ := by
  obtain ⟨M,G,H,hm,hg,hh,geom⟩ := UniformJetEvolution.uniform_forms one_pos z hz K hK CB hCB
  refine ⟨M,G,H,hm,hg,hh,?_⟩
  intro bg E ma mb s R _ rsmall u v w e hu hv hw he es ha hp ht matchE
  obtain ⟨P,F,data⟩ := at_order 0 1 one_pos.le E.principal E.lower E.forcing
  let S := fun (_ : ℕ) t => geometricField z GeometricFourierControl.w unitOp (perturb (bg.D t) z)
  let SD := fun (_ : ℕ) t => CutoffCommutator.symCell (fun d k => symbolCoeff unitOp (UniformJetEvolution.ft bg.D z t) d (GeometricFourierControl.w k))
  have forms (n) : Forms (a:=(0:ℝ)) (b:=1) (window n) (S n) (SD n) (multiplier n)
      (first one_pos.le (A E)) (DifferentiatedGalerkinLimit.lower one_pos.le (B E)) (81/1600) M G H := by
    have h := geom bg n
    refine ⟨h.coercive,h.bounded,h.time,?_,h.derivative⟩
    intro t ht v
    simpa only [show first one_pos.le (A E) t = _ from funext (ma t ht),mb t ht] using h.principal t ht v
  obtain ⟨ζ,initial,st,sx,_,joint,rapid,bound⟩ :=
    PhysicalSmoothSobolev.smooth_solution_rapid one_pos window multiplier PhysicalCutoffSequence.bounded PhysicalCutoffSequence.off
      PhysicalCutoffSequence.approx (A E) (B E) (f E)
      (fun j i l => GlobalPeriodicInput.regular 0 1 one_pos.le _ (E.principal j i l).smooth [])
      (fun i l => GlobalPeriodicInput.regular 0 1 one_pos.le _ (E.lower i l).smooth [])
      (fun i => GlobalPeriodicInput.regular 0 1 one_pos.le _ (E.forcing i).smooth [])
      (fun j i l => GlobalPeriodicTime.slice_smooth 0 1 one_pos.le _ (E.principal j i l).smooth)
      (fun i l => GlobalPeriodicTime.slice_smooth 0 1 one_pos.le _ (E.lower i l).smooth)
      (fun i => GlobalPeriodicTime.slice_smooth 0 1 one_pos.le _ (E.forcing i).smooth)
      S SD (by norm_num) hm hg hh forms P F (fun m _ => data m)
  let V := fun i => SmoothGalerkinLimit.field (fun k => ζ (i,k)) (fun _ => 1)
  let Y := fun d i => SmoothGalerkinLimit.field (fun k => ζ (i,k)) (fun k => mult k d)
  have smooth : ContDiffOn ℝ Inf (readSlab V) cube := by
    apply contDiffOn_pi.mpr; intro i
    exact (joint i []).mono (fun _ hx => ⟨hx.1,Set.mem_univ _⟩)
  have sol := solve_galerkin_ball rsmall hu hv hw he es ha hp ht (A E) (B E) (f E) V Y smooth st sx
    matchE.ax matchE.ay matchE.low matchE.src
  exact ⟨V,sol.1,sol.2,bound,ζ,rfl,rapid,initial,st⟩

theorem right_inverse (z : Jet) (hz : Good z) (K : Set (JetsT 4)) (hK : IsCompact K) (CB : ℝ) (hCB : 0≤CB) :
    ∃ M G H : ℝ, 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (bg : UniformJetEvolution.Background 0 1 z K CB) (E : Extension),
    (∀ t∈Icc (0:ℝ) 1, ∀ j, first one_pos.le (A E) t j=realBlock (bg.D t j) (bg.cd t j)) →
    (∀ t∈Icc (0:ℝ) 1, DifferentiatedGalerkinLimit.lower one_pos.le (B E) t=realBlock (bg.E t) (bg.ce t)) →
    ∀ (s R : ℝ), 0<R → R≤1/6 → ∀ (u : T → T) (v : T → N) (w : T → ℝ) (e : T → J3),
    ContDiffOn ℝ Inf u (Metric.ball 0 R) → ContDiffOn ℝ Inf v (Metric.ball 0 R) →
    ContDiffOn ℝ Inf w (Metric.ball 0 R) → (∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) (Metric.ball 0 R)) →
    (∀ x ∈ Metric.ball 0 R, ∀ i j,e x i j=e x j i) → (∀ x ∈ Metric.ball 0 R, 0<1+s*w x) →
    (∀ x ∈ Metric.ball 0 R, 2<(pivot (actualJet s u v x)).det) →
    (∀ x ∈ Metric.ball 0 R, 4<(ThreeMovingPencil.time (actualJet s u v x)).det) →
    Matches E s R u v w e →
    ∃ V : Comps → UnitSlab,
      let b := state s u v (realSolution (TorusCauchyRightInverse.shift (readSlab V) TorusCauchyRightInverse.center)) (PhysicalRightInverse.datum s w e)
      (∀ i, ContDiffOn ℝ Inf (fun x => b x i) (Metric.ball 0 R)) ∧
      (∀ x ∈ Metric.ball 0 R, ∀ p q : T,
        HasDerivAt (fun τ : ℝ => ThreeParameterMap.reducedMap s
          (fun y => u y+τ • hor (b y)) (fun y => v y+τ • vert (b y))
          (fun y => w y+τ*(-2*(1+s*w y)*b y (.inr 2))) x p q)
          (∑ i, ∑ j, e x i j*p i*q j) 0) ∧
      Sharp M G H E V := by
  obtain ⟨M,G,H,hm,hg,hh,out⟩ := right_inverse_with_trace z hz K hK CB hCB
  refine ⟨M,G,H,hm,hg,hh,?_⟩
  intro bg E ma mb s r hr small u v w e hu hv hw he es pos hp ht matchE
  obtain ⟨V,sm,var,sharp,_⟩ := out bg E ma mb s r hr small u v w e hu hv hw he es pos hp ht matchE
  exact ⟨V,sm,var,sharp⟩

#print axioms right_inverse_with_trace
#print axioms right_inverse
end
end Schlafli.PhysicalBallInverse