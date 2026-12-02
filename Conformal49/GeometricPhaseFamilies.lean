import Conformal49.BackgroundChartFamily
import Conformal49.GeometricCoefficientFamilies

/-! The actual Hamilton--Jacobi phase, its transport matrix and its
fundamental solutions on one fixed cylinder for all nearby backgrounds. -/
namespace Conformal49.BackgroundChartFamily.Family
open Set Metric Matrix Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi FiniteFamilyBounds
open ReferenceRays (PhaseSpace)
open PhaseRays (energy)
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 850000
variable {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)
include a
attribute [local irreducible] principalCoefficient

private theorem physical : Estimates (input (ball (0:E) R) G) (ball (0:E) R) (fun i => principalCoefficient (G i)) :=
  (GeometricCoefficientFamilies.coefficients_of_embeddings isOpen_ball G a.smooth a.S a.compact a.regular a.inside).1

omit a in
private theorem hamilton_model {B : Budget ι} {U : Set E} {Z : Set TimePhase} {A : ι → E → Coeff}
    (p : Estimates B U A) (uo : IsOpen U) (zo : IsOpen Z) (inside : MapsTo posCoord Z U)
    (freq : Estimates B Z (fun _ => (freqCoord : TimePhase → E))) :
    Estimates B Z (fun i z => polynomial (A i z.2.1,z.2.2)) := by
  have spatial := Estimates.pre_linear (b := B) (f := A) (U := Z) p uo posCoord inside
  have pairEst := Estimates.pair (b := B) (U := Z) (f := fun i => A i ∘ posCoord)
    (g := fun _ => (freqCoord : TimePhase → E)) spatial freq zo
  exact Estimates.smooth_model (b := B) (U := Z) (f := fun i z => (A i (posCoord z),freqCoord z))
    pairEst zo polynomial FieldJetBounds.chart_energy_smooth

private theorem energy_jets : Estimates (input (ball (0:E) R) G) (src T d) (fun i z => energy (G i) z.2) := by
  have within : MapsTo posCoord (src T d) (ball (0:E) R) := fun _ h => Metric.ball_subset_ball a.room h.2.1
  exact hamilton_model (A := fun i => principalCoefficient (G i)) a.physical isOpen_ball (box_open ..)
    within (coords (input (ball (0:E) R) G) (4*T) (4*d) (3/2)).2.2

theorem phase_jets : Estimates (input (ball (0:E) R) G) (tgt T d) (fun i => phase (a.object i).solver.chart) := by
  let B := input (ball (0:E) R) G
  have so : IsOpen (src T d) := box_open ..
  have vo : IsOpen (tgt T d) := box_open ..
  obtain ⟨time,pos,freq⟩ := coords B (4*T) (4*d) (3/2)
  let ev (k : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have dot : Estimates B (src T d) (fun _ (z : TimePhase) => z.2.2 ⬝ᵥ z.2.1) :=
    Estimates.sum Finset.univ _ so (fun k _ => (freq.post so (ev k)).mul (pos.post so (ev k)) so)
  have weighted := ((Estimates.constant (b := B) (3:ℝ) (src T d)).mul time so).mul a.energy_jets so
  exact (dot.add weighted so).compose a.lifts vo so a.lifts_inside

theorem operators (j k : Fin 4) : WaveWordJets.Controlled (b := input (ball (0:E) R) G)
    (U := tgt T d) (fun i => OperatorEntries.entry (G i) j k) := by
  have pd := a.d_pos
  have room := a.room
  apply GeometricCoefficientFamilies.entries isOpen_ball G a.smooth a.S a.compact a.regular a.inside _ (box_open ..)
  exact fun z hz => Metric.ball_subset_ball (by linarith) hz.2.1

theorem reaction : Estimates (input (ball (0:E) R) G) (tgt T d)
    (fun i => TransportReaction.reaction (G i) (phase (a.object i).solver.chart)) :=
  WaveWordJets.reaction (box_open ..) a.operators a.phase_jets

theorem along : Estimates (input (ball (0:E) R) G) (initial T d)
    (fun i => TransportSolver.alongRay (a.object i).solver.chart) :=
  a.reaction.compose (a.forward.mono a.smaller) (box_open ..) (box_open ..) a.forward_inside

theorem frames :
    Estimates (input (ball (0:E) R) G) (initial T d) (fun i => (a.object i).solver.frame.F) ∧
    Estimates (input (ball (0:E) R) G) (initial T d) (fun i z => Ring.inverse ((a.object i).solver.frame.F z)) := by
  let C := TransportFrameJets.bound PhaseSpace E (4*T)
  have cn : ∀ n M, 0 ≤ C n M := (Classical.choose_spec (TransportFrameJets.on_strip (P := PhaseSpace) (V := E) (4*T))).1
  constructor
  · refine ⟨fun i => a.frame_strip i ▸ (a.object i).solver.frame.smooth,fun n => transform (a.along.orders n) ?_⟩
    exact fun M mn => ⟨C n M,cn n M,fun i h => ((a.object i).frame_jets n M mn h).1⟩
  · refine ⟨fun i => a.frame_strip i ▸ (a.object i).solver.frame.inverse_smooth,fun n => transform (a.along.orders n) ?_⟩
    exact fun M mn => ⟨C n M,cn n M,fun i h => ((a.object i).frame_jets n M mn h).2⟩

end
end Conformal49.BackgroundChartFamily.Family
