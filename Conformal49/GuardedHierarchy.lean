import Conformal49.GuardedReaction
import Conformal49.GuardedIntegration
import Conformal49.FrameIdentification
import Conformal49.TransportSolutionFamilies

/-! Frequency-weighted finite-loss estimates for the selected physical frame and
its inverse, the inhomogeneous transport solver and every fixed amplitude. -/
namespace Conformal49.GuardedChart
open Set Filter Metric GuardedFamilies BackgroundChartFamily
open Schlafli.FourDimReconstruction HamiltonFamily HamiltonJacobi
open ReferenceRays (PhaseSpace)
open AmplitudeHierarchy (history)
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
variable {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)

theorem frames :
    Fixed (input (ball (0:E) R) G) (initial T d) (fun i => (a.object i).solver.frame.F) ∧
    Fixed (input (ball (0:E) R) G) (initial T d) (fun i z => Ring.inverse ((a.object i).solver.frame.F z)) := by
  let B := input (ball (0:E) R) G
  let U := CommonTransportGeometry.initial d
  have uo : IsOpen U := isOpen_ball.prod isOpen_ball
  have so : IsOpen (initial T d) := box_open ..
  have j := along a
  have laws (i) := FrameIdentification.on_strip (a.object i).solver.frame ((a.frame_strip i).symm ▸ j.smooth i)
  let L := ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
  let N := -(ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip
  have init := Estimates.constant (b := B) (1 : E →L[ℝ] E) (fun _ => U)
  have leftF := GuardedIntegration.endpoint (T := 4*T) uo (j.post (fun _ => so) L) init
  have rightF := GuardedIntegration.endpoint (T := 4*T) uo (j.post (fun _ => so) N) init
  constructor
  · apply leftF.congr_on (fun _ => so)
    exact fun i x hx => (laws i).1 ((a.frame_strip i).symm ▸ hx)
  · apply rightF.congr_on (fun _ => so)
    exact fun i x hx => (laws i).2 ((a.frame_strip i).symm ▸ hx)

theorem solve {f : ι → PhaseSpace → E} {q : ι → TimePhase → E}
    (jf : Fixed (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f)
    (jq : Estimates (input (ball (0:E) R) G) a.terminal q) :
    Estimates (input (ball (0:E) R) G) a.terminal (fun i => (a.object i).solver.solve (f i) (q i)) := by
  let D := initial T d
  let U := CommonTransportGeometry.initial d
  have po : IsOpen U := isOpen_ball.prod isOpen_ball
  have so : IsOpen D := box_open ..
  have proj := (forward a).restrict (fun _ => a.smaller)
  have rhs := jq.compose proj (fun _ => so) a.terminal_open a.project_to_terminal
  have start := jf.pre_linear (U := fun _ => D) (fun _ => po) (ContinuousLinearMap.snd ℝ ℝ PhaseSpace) (fun _ _ h => h.2)
  obtain ⟨F,J⟩ := frames a
  have integrand := J.apply rhs (fun _ => so)
  have integrated := GuardedIntegration.primitive (T := 4*T) (U := U) po integrand
  have value := F.apply (start.add integrated (fun _ => so)) (fun _ => so)
  exact value.compose ((lifts a).restrict a.in_target) a.terminal_open (fun _ => so) a.lift_to_initial

theorem part {v : ι → TimePhase → E} (hv : Estimates (input (ball (0:E) R) G) a.terminal v) (n : ℕ) :
    Estimates (input (ball (0:E) R) G) a.terminal (fun i => AmplitudeJets.part (G i) (phase (a.object i).solver.chart) n (v i)) := by
  apply GuardedWords.part a.terminal_open _ ((phase_jets a).restrict a.in_target) hv n
  intro j k
  obtain ⟨vec,scal⟩ := entries a j k
  exact ⟨vec.restrict a.in_target,scal.restrict a.in_target⟩

theorem histories {f : ι → PhaseSpace → E}
    (jf : Fixed (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f) (n : ℕ) :
    Estimates (input (ball (0:E) R) G) a.terminal (fun i => (history (a.object i).solver (f i) n).1) ∧
    Estimates (input (ball (0:E) R) G) a.terminal (fun i => (history (a.object i).solver (f i) n).2.1) ∧
    Estimates (input (ball (0:E) R) G) a.terminal (fun i => (history (a.object i).solver (f i) n).2.2) := by
  let B := input (ball (0:E) R) G
  have zero := Estimates.constant (b := B) (0:E) a.terminal
  have start := Estimates.constant (b := B) (0:E) (fun _ => CommonTransportGeometry.initial d)
  induction n with
  | zero => exact ⟨solve a jf zero,zero,zero⟩
  | succ n ih =>
    obtain ⟨h,j,k⟩ := ih
    have sum := (((part a h 2).add (part a j 1) a.terminal_open).add (part a k 0) a.terminal_open).neg a.terminal_open
    exact ⟨solve a start sum,h,j⟩

end
end Conformal49.GuardedChart
