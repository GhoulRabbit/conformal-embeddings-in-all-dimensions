import Conformal49.GuardedOperations
import Conformal49.BackgroundChartFamily
import Conformal49.GeometricCoefficientFamilies
import Conformal49.ReferenceJetControl

/-! The true ray, inverse position, Hamiltonian and eikonal phase have
a fixed finite loss for each construction, uniform in the derivative order. -/
namespace Conformal49.GuardedChart
open Set Filter Metric Matrix Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceNeighborhood (jet Jet pivotMatrix coefficients)
open ReferenceFlow (ThirdJet thirdJet)
open HamiltonFamily HamiltonJacobi GuardedFamilies BackgroundChartFamily
open ReferenceRays (PhaseSpace)
open PhaseRays (energy)
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
variable {ι : Type} {R T d b : ℝ} {G : ι → E → W}

abbrev Fixed {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : Budget ι) (U : Set X) (f : ι → X → Y) := Estimates B (fun _ => U) f

theorem coords (B : Budget ι) (T x y : ℝ) :
    Fixed B (box T x y) (fun _ => (timeCoord : TimePhase → ℝ)) ∧
    Fixed B (box T x y) (fun _ => (posCoord : TimePhase → E)) ∧
    Fixed B (box T x y) (fun _ => (freqCoord : TimePhase → E)) := by
  refine ⟨Estimates.linear_function _ _ T ?_,Estimates.linear_function _ _ x ?_,Estimates.linear_function _ _ y ?_⟩
  · exact fun _ _ hq => abs_le.mpr ⟨hq.1.1.le,hq.1.2.le⟩
  · exact fun _ _ hq => (mem_ball_zero_iff.mp hq.2.1).le
  · exact fun _ _ hq => (mem_ball_zero_iff.mp hq.2.2).le

variable (a : Family G R T d b)

private theorem ray_foot_bounds (l n : ℕ) (S : Set ι) (P : ι → ℝ) (p1 : ∀ i, 1 ≤ P i)
    (h : (input (ball (0:E) R) G).test S P (l+4) (n+4)) :
    Bound S P (fun _ => src T d) (fun i => (a.object i).solver.ray.ray) l n ∧
    Bound S P (fun _ => tgt T d) (fun i => foot (a.object i).solver.chart) l n := by
  obtain ⟨M,mn,raw⟩ := h
  let C := a.scaleBounds l n M
  have cn : 0 ≤ C := a.scaleBounds_nonneg .. 
  have both (i) (hi : i ∈ S) := a.scaleControl i l n M mn (P i) (p1 i)
    (fun k hk x hx => raw i hi k (by omega) x hx)
  have weight (i) : C*(P i)^(n-(l+1)) ≤ C*(P i)^(n-l) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p1 i) (by omega)) cn
  exact ⟨⟨C,cn,fun i hi x hx => ((both i hi).1 n le_rfl x hx).trans (weight i)⟩,
    ⟨C,cn,fun i hi x hx => ((both i hi).2 n le_rfl x hx).trans (weight i)⟩⟩

theorem rays : Fixed (input (ball (0:E) R) G) (src T d) (fun i => (a.object i).solver.ray.ray) :=
  ⟨fun i => a.ray_strip i ▸ (a.object i).solver.ray.smooth,4,fun l n S P p1 h => (ray_foot_bounds a l n S P p1 h).1⟩

theorem feet : Fixed (input (ball (0:E) R) G) (tgt T d) (fun i => foot (a.object i).solver.chart) :=
  ⟨fun i => (a.object i).generates.2.1,4,fun l n S P p1 h => (ray_foot_bounds a l n S P p1 h).2⟩

theorem lifts : Fixed (input (ball (0:E) R) G) (tgt T d) (fun i => (a.object i).solver.chart.lift) := by
  have vo : IsOpen (tgt T d) := box_open ..
  obtain ⟨time,_,freq⟩ := coords (input (ball (0:E) R) G) (4*T) (2*d) (5/4)
  apply (time.pair ((feet a).pair freq (fun _ => vo)) (fun _ => vo)).congr_on (fun _ => vo)
  intro i q hq
  have eqn := (a.object i).solver.chart.reaches q ((a.object i).chart_eq.symm ▸ hq)
  have et := congrArg (fun z : TimePhase => z.1) eqn
  have ef := congrArg (fun z : TimePhase => z.2.2) eqn
  exact Prod.ext et (Prod.ext rfl ef)

theorem forward : Fixed (input (ball (0:E) R) G) (src T d) (fun i => (a.object i).solver.ray.projection) := by
  have so : IsOpen (src T d) := box_open ..
  obtain ⟨time,_,freq⟩ := coords (input (ball (0:E) R) G) (4*T) (4*d) (3/2)
  exact time.pair (((rays a).post (fun _ => so) (ContinuousLinearMap.fst ℝ E E)).pair freq (fun _ => so)) (fun _ => so)

theorem jet_family {U : Set E} (uo : IsOpen U) (sg : ∀ i, ContDiffOn ℝ ord (G i) U) :
    Fixed (input U G) U (fun i => jet (G i)) := by
  refine ⟨fun i => ReferenceNeighborhood.jet_smooth uo (sg i),2,?_⟩
  intro l n S P p1 test
  obtain ⟨M,mn,raw⟩ := test
  refine ⟨M,mn,?_⟩
  intro i hi x hx
  have j := GuardedJets.plain (raw i hi) (p1 i) mn (j := n+2) le_rfl
  have cap := ReferenceJetControl.second uo (sg i) n (mul_nonneg mn (pow_nonneg (zero_le_one.trans (p1 i)) _)) j n le_rfl x hx
  simpa only [Nat.add_sub_add_right] using cap

include a

theorem physical :
    Fixed (input (ball (0:E) R) G) (ball (0:E) R) (fun i => principalCoefficient (G i)) ∧
    ∀ j, Fixed (input (ball (0:E) R) G) (ball (0:E) R) (fun i => reducedOperator (G i) (OperatorEntries.basis j)) := by
  let J : Set Jet := Prod.fst '' a.S
  have compact : IsCompact J := a.compact.image continuous_fst
  let V := {z : Jet | (pivotMatrix z).det ≠ 0}
  have vo : IsOpen V := isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)
  have sub : J ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact a.regular p hp
  have inside (i) : MapsTo (jet (G i)) (ball (0:E) R) J := fun x hx => ⟨thirdJet (G i) x,a.inside i x hx,rfl⟩
  have jf := jet_family isOpen_ball a.smooth
  constructor
  · exact (jf.compact_model (fun _ => isOpen_ball) vo coefficients ReferenceNeighborhood.coefficients_smooth_on_regular J compact sub inside).congr_on
      (fun _ => isOpen_ball) (fun i x _ => (ReferenceNeighborhood.coefficients_jet (G i) x).symm)
  · intro j
    exact (jf.compact_model (fun _ => isOpen_ball) vo (GeometricCoefficientFamilies.low j)
      (GeometricCoefficientFamilies.low_smooth j) J compact sub inside).congr_on (fun _ => isOpen_ball)
      (fun i x _ => GeometricCoefficientFamilies.low_value (G i) x j)

attribute [local irreducible] principalCoefficient

theorem energy_jets : Fixed (input (ball (0:E) R) G) (src T d) (fun i z => energy (G i) z.2) := by
  let B := input (ball (0:E) R) G
  have so : IsOpen (src T d) := box_open ..
  have within : MapsTo posCoord (src T d) (ball (0:E) R) := fun _ h => Metric.ball_subset_ball a.room h.2.1
  have spatial := ((physical a).1).pre_linear (U := fun _ => src T d) (fun _ => isOpen_ball) posCoord (fun _ => within)
  have freq := (coords B (4*T) (4*d) (3/2)).2.2
  have pairEst := Estimates.pair (b := B) (U := fun _ => src T d) (f := fun i => principalCoefficient (G i) ∘ posCoord)
    (g := fun _ => (freqCoord : TimePhase → E)) spatial freq (fun _ => so)
  exact pairEst.smooth_model (fun _ => so) polynomial FieldJetBounds.chart_energy_smooth

theorem phase_jets : Fixed (input (ball (0:E) R) G) (tgt T d) (fun i => phase (a.object i).solver.chart) := by
  let B := input (ball (0:E) R) G
  have so : IsOpen (src T d) := box_open ..
  have vo : IsOpen (tgt T d) := box_open ..
  obtain ⟨time,pos,freq⟩ := coords B (4*T) (4*d) (3/2)
  let ev (k : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have dot : Fixed B (src T d) (fun _ (z : TimePhase) => z.2.2 ⬝ᵥ z.2.1) :=
    Estimates.sum Finset.univ _ (fun _ => so) (fun k _ => (freq.post (fun _ => so) (ev k)).mul (pos.post (fun _ => so) (ev k)) (fun _ => so))
  have weighted := ((Estimates.constant (b := B) (3:ℝ) (fun _ => src T d)).mul time (fun _ => so)).mul (energy_jets a) (fun _ => so)
  exact (dot.add weighted (fun _ => so)).compose (lifts a) (fun _ => vo) (fun _ => so) a.lifts_inside
end
end Conformal49.GuardedChart
