import Conformal49.GuardedChart
import Conformal49.GuardedWords
import Conformal49.GeometricPhaseFamilies

/-! The original matrix coefficients, phase-dependent reaction and
transport coefficient along the forward chart, with one fixed derivative loss. -/
namespace Conformal49.GuardedChart
open Set Metric Matrix Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi GuardedFamilies BackgroundChartFamily
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)
include a
attribute [local irreducible] principalCoefficient reducedOperator

theorem entries_on {U : ι → Set TimePhase} (vo : ∀ i, IsOpen (U i)) (into : ∀ i, MapsTo posCoord (U i) (ball (0:E) R))
    (j k : Fin 4) : GuardedWords.Controlled (b := input (ball (0:E) R) G) (U := U) (fun i => OperatorEntries.entry (G i) j k) := by
  obtain ⟨coeff,low⟩ := physical a
  let component : Coeff →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => E) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => (Fin 4 → E)) j)
  let val : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  refine ⟨?_,?_⟩
  · exact (coeff.pre_linear (U := U) (fun _ => isOpen_ball) posCoord into).post vo component
  · exact ((low k).pre_linear (U := U) (fun _ => isOpen_ball) posCoord into).post vo val

theorem entries (j k : Fin 4) : GuardedWords.Controlled (b := input (ball (0:E) R) G)
    (U := fun _ => tgt T d) (fun i => OperatorEntries.entry (G i) j k) := by
  apply entries_on a (fun _ => box_open ..) _ j k
  exact fun _ _ hz => Metric.ball_subset_ball (by linarith [a.room,a.d_pos]) hz.2.1

theorem reaction : Fixed (input (ball (0:E) R) G) (tgt T d)
    (fun i => TransportReaction.reaction (G i) (phase (a.object i).solver.chart)) :=
  GuardedWords.reaction (fun _ => box_open ..) (entries a) (phase_jets a)

theorem along : Fixed (input (ball (0:E) R) G) (initial T d)
    (fun i => TransportSolver.alongRay (a.object i).solver.chart) :=
  (reaction a).compose ((forward a).restrict (fun _ => a.smaller)) (fun _ => box_open ..) (fun _ => box_open ..) a.forward_inside

end
end Conformal49.GuardedChart
