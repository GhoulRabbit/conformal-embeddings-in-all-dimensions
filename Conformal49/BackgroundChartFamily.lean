import Conformal49.UniformReferencePhase
import Conformal49.FamilyOperations

/-! The family consists of every eligible background on one fixed ball.
The reference chooses its chart sizes and bounds before the background. -/
namespace Conformal49.BackgroundChartFamily
open Set Filter Metric Schlafli.FourDimReconstruction HamiltonFamily HamiltonJacobi
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open ReferenceFlow (ThirdJet thirdJet)
open FieldJetBounds (fourthData)
open FiniteFamilyBounds UniformReferencePhase
open scoped ContDiff Topology
noncomputable section
variable {ι : Type}

def Eligible (A : E → W) (R ε : ℝ) :=
  {G : E → W // ContDiffOn ℝ ord G (ball (0:E) R) ∧
    ∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData A x) < ε}

structure Family (G : ι → E → W) (R T d b : ℝ) where
  d_pos : 0 < d
  room : 4*d ≤ R
  smooth : ∀ i, ContDiffOn ℝ ord (G i) (ball (0:E) R)
  object : ∀ i, TransportData (G i) R T d b
  S : Set ThirdJet
  compact : IsCompact S
  regular : ∀ j ∈ S, FieldJetBounds.regular j.1
  inside : ∀ i x, x ∈ ball (0:E) R → thirdJet (G i) x ∈ S
  clock : ∀ i, (object i).solver.ray.T = 4*T
  base : ∀ i, (object i).solver.ray.B = UniformHamiltonChart.initialSet d
  scaleBounds : ℕ → ℕ → ℝ → ℝ
  scaleBounds_nonneg : ∀ l n M, 0 ≤ scaleBounds l n M
  scaleControl : ∀ i, RayInputBounds.Guarded R (4*T) d (G i) (object i).solver.ray.ray
    (foot (object i).solver.chart) scaleBounds

theorem at_reference {O F a} (ref : Reference O F a) :
    ∃ R ε T d b : ℝ, 0 < R ∧ 0 < ε ∧ 0 < T ∧ 0 < d ∧ 0 < b ∧ b ≤ d/4 ∧
      closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      Nonempty (Family (fun i : Eligible (inChart F) R ε => i.1) R T d b) := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,sub,room,S,H,cs,reg,nn,every⟩ := guarded_chart_data ref
  choose obj inside clock base control using fun i : Eligible (inChart F) R ε => every i.1 i.2.1 i.2.2
  exact ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,sub,⟨⟨hd,room,fun i => i.2.1,obj,S,cs,reg,inside,clock,base,H,nn,control⟩⟩⟩

abbrev box (T x y : ℝ) : Set TimePhase := Ioo (-T) T ×ˢ (ball (0:E) x ×ˢ ball (0:E) y)
abbrev src (T d : ℝ) := box (4*T) (4*d) (3/2)
abbrev tgt (T d : ℝ) := UniformHamiltonChart.cylinder (4*T) d
abbrev initial (T d : ℝ) := box (4*T) d (5/4)

theorem box_open (T x y : ℝ) : IsOpen (box T x y) := isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)

def timeCoord : TimePhase →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × E)
def posCoord : TimePhase →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))
def freqCoord : TimePhase →L[ℝ] E := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))

theorem coords (budget : Budget ι) (T x y : ℝ) :
    Estimates budget (box T x y) (fun _ => (timeCoord : TimePhase → ℝ)) ∧
    Estimates budget (box T x y) (fun _ => (posCoord : TimePhase → E)) ∧
    Estimates budget (box T x y) (fun _ => (freqCoord : TimePhase → E)) := by
  refine ⟨Estimates.linear_function _ _ T ?_,Estimates.linear_function _ _ x ?_,Estimates.linear_function _ _ y ?_⟩
  · intro q hq
    exact abs_le.mpr ⟨hq.1.1.le,hq.1.2.le⟩
  · exact fun _ hq => (mem_ball_zero_iff.mp hq.2.1).le
  · exact fun _ hq => (mem_ball_zero_iff.mp hq.2.2).le

namespace Family
variable {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)

def H := a.scaleBounds 0

theorem nonneg (n : ℕ) (M : ℝ) : 0 ≤ a.H n M := a.scaleBounds_nonneg 0 n M

theorem control (i : ι) : RayInputBounds.Controls R (4*T) d (G i) (a.object i).solver.ray.ray
    (foot (a.object i).solver.chart) a.H := (a.scaleControl i).plain

theorem ray_strip (i : ι) : (a.object i).solver.ray.strip = src T d := by
  unfold HamiltonFamily.Patch.strip
  rw [a.clock i,a.base i]
  rfl

theorem frame_strip (i : ι) : (a.object i).solver.frame.strip = initial T d := by
  unfold FundamentalTransport.Frame.strip
  rw [(a.object i).time_eq,(a.object i).source_eq]
  rfl

theorem rays : Estimates (input (ball (0:E) R) G) (src T d) (fun i => (a.object i).solver.ray.ray) := by
  refine ⟨fun i => a.ray_strip i ▸ (a.object i).solver.ray.smooth,?_⟩
  intro n
  exact ⟨max 1 n + 3, fun M mn => ⟨a.H n M,a.nonneg n M,fun i h => (a.control i n M mn h).1⟩⟩

theorem feet : Estimates (input (ball (0:E) R) G) (tgt T d) (fun i => foot (a.object i).solver.chart) := by
  refine ⟨fun i => (a.object i).generates.2.1,?_⟩
  intro n
  exact ⟨max 1 n + 3, fun M mn => ⟨a.H n M,a.nonneg n M,fun i h => (a.control i n M mn h).2⟩⟩

theorem lifts : Estimates (input (ball (0:E) R) G) (tgt T d) (fun i => (a.object i).solver.chart.lift) := by
  let V := tgt T d
  have vo : IsOpen V := box_open .. 
  obtain ⟨time,_,freq⟩ := coords (input (ball (0:E) R) G) (4*T) (2*d) (5/4)
  apply (time.pair (a.feet.pair freq vo) vo).congr_on vo
  intro i q hq
  have eqn := (a.object i).solver.chart.reaches q ((a.object i).chart_eq.symm ▸ hq)
  have et := congrArg (fun z : TimePhase => z.1) eqn
  have ef := congrArg (fun z : TimePhase => z.2.2) eqn
  exact Prod.ext et (Prod.ext rfl ef)

theorem lifts_inside (i : ι) : MapsTo (a.object i).solver.chart.lift (tgt T d) (src T d) := by
  intro q hq
  rw [← a.ray_strip i]
  exact (a.object i).solver.chart.inside q ((a.object i).chart_eq.symm ▸ hq)

theorem forward : Estimates (input (ball (0:E) R) G) (src T d) (fun i => (a.object i).solver.ray.projection) := by
  have so : IsOpen (src T d) := box_open ..
  obtain ⟨time,_,freq⟩ := coords (input (ball (0:E) R) G) (4*T) (4*d) (3/2)
  exact time.pair ((a.rays.post so (ContinuousLinearMap.fst ℝ E E)).pair freq so) so

theorem momentum : Estimates (input (ball (0:E) R) G) (tgt T d) (fun i => HamiltonJacobi.momentum (a.object i).solver.chart) := by
  have so : IsOpen (src T d) := box_open ..
  exact (a.rays.post so (ContinuousLinearMap.snd ℝ E E)).compose a.lifts (box_open ..) so a.lifts_inside

include a in
theorem smaller : initial T d ⊆ src T d := by
  intro q hq
  exact ⟨hq.1,Metric.ball_subset_ball (by linarith [a.d_pos]) hq.2.1,
    Metric.ball_subset_ball (by norm_num : (5:ℝ)/4 ≤ 3/2) hq.2.2⟩

theorem forward_inside (i : ι) : MapsTo (a.object i).solver.ray.projection (initial T d) (tgt T d) := by
  intro q hq
  have h := ((a.object i).solver.at_source ((a.frame_strip i).symm ▸ hq)).2.1.1
  rwa [(a.object i).chart_eq] at h

end Family
end
end Conformal49.BackgroundChartFamily
