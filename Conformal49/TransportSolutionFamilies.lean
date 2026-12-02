import Conformal49.GeometricPhaseFamilies
import Conformal49.PrimitiveFamilyJets
import Conformal49.AmplitudeHierarchy

/-! Uniform estimates for the actual inhomogeneous transport solver and
every finite amplitude, on the entire domain of the chosen chart. -/
namespace Conformal49.BackgroundChartFamily.Family
open Set Filter Metric FiniteFamilyBounds MovingFamilyJets
open Schlafli.FourDimReconstruction HamiltonFamily HamiltonJacobi
open ReferenceRays (PhaseSpace)
open AmplitudeHierarchy (history)
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000
variable {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)

abbrev terminal (i : ι) := (a.object i).solver.domain

theorem terminal_open (i : ι) : IsOpen (a.terminal i) := (a.object i).solver.openDomain

theorem in_target (i : ι) : a.terminal i ⊆ tgt T d := by
  intro z hz
  have q := hz.1
  rwa [(a.object i).chart_eq] at q

theorem project_to_terminal (i : ι) : MapsTo (a.object i).solver.ray.projection (initial T d) (a.terminal i) :=
  fun _ hz => ((a.object i).solver.at_source ((a.frame_strip i).symm ▸ hz)).2.1

theorem lift_to_initial (i : ι) : MapsTo (a.object i).solver.chart.lift (a.terminal i) (initial T d) := by
  intro z hz
  exact a.frame_strip i ▸ hz.2

theorem solve {f : ι → PhaseSpace → E} {q : ι → TimePhase → E}
    (jf : Estimates (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f)
    (jq : On (input (ball (0:E) R) G) a.terminal q) :
    On (input (ball (0:E) R) G) a.terminal (fun i => (a.object i).solver.solve (f i) (q i)) := by
  let B := input (ball (0:E) R) G
  let D := initial T d
  let P := CommonTransportGeometry.initial d
  have po : IsOpen P := isOpen_ball.prod isOpen_ball
  have do' : IsOpen D := box_open ..
  have proj := On.of_fixed (a.forward.mono a.smaller)
  have rhs := (jq.compose proj (fun _ => do') a.terminal_open a.project_to_terminal).fixed
  have start := jf.pre_linear (U := D) po (ContinuousLinearMap.snd ℝ ℝ PhaseSpace) (fun _ h => h.2)
  obtain ⟨F,J⟩ := a.frames
  have integrand := J.apply rhs do'
  have integrated := PrimitiveFamilyJets.primitive (T := 4*T) (U := P) po integrand
  have value := F.apply (start.add integrated do') do'
  have lift := (On.of_fixed a.lifts).restrict a.in_target
  exact (On.of_fixed value).compose lift a.terminal_open (fun _ => do') a.lift_to_initial

theorem part {v : ι → TimePhase → E} (hv : On (input (ball (0:E) R) G) a.terminal v) (n : ℕ) :
    On (input (ball (0:E) R) G) a.terminal (fun i => AmplitudeJets.part (G i) (phase (a.object i).solver.chart) n (v i)) := by
  apply MovingAmplitudeWords.part a.terminal_open _ ((On.of_fixed a.phase_jets).restrict a.in_target) hv n
  intro j k
  obtain ⟨vec,scal⟩ := a.operators j k
  exact ⟨(On.of_fixed vec).restrict a.in_target,(On.of_fixed scal).restrict a.in_target⟩

theorem histories {f : ι → PhaseSpace → E}
    (jf : Estimates (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f) (n : ℕ) :
    On (input (ball (0:E) R) G) a.terminal (fun i => (history (a.object i).solver (f i) n).1) ∧
    On (input (ball (0:E) R) G) a.terminal (fun i => (history (a.object i).solver (f i) n).2.1) ∧
    On (input (ball (0:E) R) G) a.terminal (fun i => (history (a.object i).solver (f i) n).2.2) := by
  let B := input (ball (0:E) R) G
  have zero := On.constant (b := B) (0:E) a.terminal
  have start := Estimates.constant (b := B) (0:E) (CommonTransportGeometry.initial d)
  induction n with
  | zero => exact ⟨a.solve jf zero,zero,zero⟩
  | succ n ih =>
    obtain ⟨h,j,k⟩ := ih
    have sum := (((a.part h 2).add (a.part j 1) a.terminal_open).add (a.part k 0) a.terminal_open).neg a.terminal_open
    exact ⟨a.solve start sum,h,j⟩

end
end Conformal49.BackgroundChartFamily.Family
