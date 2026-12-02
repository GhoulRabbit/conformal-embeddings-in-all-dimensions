import Schlafli.ChosenRawUpdate

namespace Schlafli.ChosenStageSolver
open Set ParameterVariation ThreePolynomialSeed ThreeParameterMap ConcreteNewtonStage
open ThreeMovingPencil MovingMetricIdentity MovingEvolution SeedBallTrace SeedFourierBallInverse
open PhysicalChartExtension FourierSeedTube FourierRawJetBounds ChosenRawUpdate
open FourierSeedBackground FourierStageGeometry NewtonFourierTail NewtonTorusSmoothing
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxRecDepth 700
set_option maxHeartbeats 850000

def Candidate (M G H s : ℝ) (S : State) (g : Data) :=
  {b : Solution M G H s S.1 S.2.1 S.2.2 (residual g) //
    ∀ q, ContDiffOn ℝ ∞ (component b q) (Metric.ball 0 (1/100))}

/-- A total solver of the exact Newton driver type. When a regular solution
exists, it selects once from solutions together with their all-order, same-trace
certificate. Selection is independent of frequency scales and interpolants. -/
def solve (M G H s : ℝ) (S : State) (g : Data) : Raw := by
  classical
  exact if h : Nonempty (Candidate M G H s S g) then raw (Classical.choice h).val else 0

def Issued (M G H s : ℝ) (S : State) (g : Data) : Prop :=
  ∃ b : Candidate M G H s S g, solve M G H s S g=raw b.val

theorem issued_of_candidate {M G H s : ℝ} {S : State} {g : Data}
    {c : Solution M G H s S.1 S.2.1 S.2.2 (residual g)}
    (hc : ∀ q, ContDiffOn ℝ ∞ (component c q) (Metric.ball 0 (1/100))) : Issued M G H s S g := by
  classical
  have ne : Nonempty (Candidate M G H s S g) := ⟨⟨c,hc⟩⟩
  exact ⟨Classical.choice ne,by simp [solve,ne]⟩

theorem metric_law {M G H s : ℝ} {S : State} {g : Data} (go : Issued M G H s S g)
    (cg : ∀ i j, ContinuousOn (g i j) SeeleyNewtonTorus.domain)
    (x : T) (hx : x∈smallBall) (p q : T) :
    let D := read (solve M G H s S g)
    HasDerivAt (fun τ:ℝ => reducedMap s (fun y => S.1 y+τ • D.1 y)
       (fun y => S.2.1 y+τ • D.2.1 y) (fun y => S.2.2 y+τ*D.2.2 y) x p q)
      (∑ i,∑ j, g i j x*p i*q j) 0 := by
  obtain ⟨b,eq⟩ := go
  rw [eq]
  exact actual_derivative g cg b.val (fun q => (b.property q).continuousOn.mono (contains_box (by norm_num))) x hx p q

/-- All six returned torus components have finite H^m for every m. -/
theorem coordinate_energy {M G H s : ℝ} {S : State} {g : Data} (b : Candidate M G H s S g)
    (q : Six) (m : ℕ) : Summable (mass m (coeff (extendOne (component b.val q)))) :=
  source_energy (fun _ _ => component b.val q) (r:=1/100) (by norm_num) (fun _ _ => b.property q) 0 0 m

theorem stages :
    ∃ η M G H : ℝ, 0<η ∧ 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ {ι : Type} (J : Finset ι) (τ : ι→ℝ), (∀ j∈J,1≤τ j) →
    ∀ (U : ι→Fin 3→Field) (V : ι→Fin 2→Field) (W : ι→Fin 1→Field)
      (s : ℝ), |s|≤η →
    (∀ i,∑ j ∈ J, multiplier 7 * normAt 10 (NewtonTorusSmoothing.smooth (τ j) (U j i))≤η) →
    (∀ i,∑ j ∈ J, multiplier 7 * normAt 10 (NewtonTorusSmoothing.smooth (τ j) (V j i))≤η) →
    (∑ j ∈ J,multiplier 7 * normAt 10 (NewtonTorusSmoothing.smooth (τ j) (W j 0))≤η) →
    ∀ (g : ConcreteNewtonStage.Data) (r : ℝ), 1/128<r →
    (∀ i j, ContDiffOn ℝ ∞ (g i j) (Metric.ball 0 r)) →
    (∀ x∈smallBall, ∀ i j,g i j x=g j i x) →
    Issued M G H s (cubic+series J τ U,seedNormal+series J τ V,scalarSeed+fun p => series J τ W p 0) g := by
  obtain ⟨CB,hCB,η,hη,K,hK,geo⟩ := fourier_backgrounds 0 1
  obtain ⟨M,G,H,hm,hg,hh,run⟩ := PhysicalChartInverse.solve_with_trace (rawSeed 0) (MovingSeedJet.seed_good 0) K hK CB hCB
  refine ⟨η,M,G,H,hη,hm,hg,hh,?_⟩
  intro ι J τ hτ U V W s hs bu bv bw g r hr sg sym
  have hc (i j) : ContinuousOn (g i j) SeeleyNewtonTorus.domain := (sg i j).continuousOn.mono (contains_box hr)
  have reg := source_energy g hr sg
  obtain ⟨⟨bg,ed,ee⟩,guard⟩ := geo J τ hτ U V W s hs bu bv bw
  have su := (assemble_pi hη.le (fun i => series_bound J τ hτ U i (bu i))).smooth
  have sv := (assemble_pi hη.le (fun i => series_bound J τ hτ V i (bv i))).smooth
  have sw := (series_bound J τ hτ W 0 bw).smooth
  have he (i j) := (NewtonFullField.real_smooth _ (reg i j)).contDiffOn (s:=inputBall)
  have es (x) (hx : x∈smallBall) (i j) : residual g x i j=residual g x j i := by
    rw [residual_on g hc hx,residual_on g hc hx,sym x hx]
  have sub : inputBall ⊆ Metric.closedBall (0:T) 1 := fun _ h => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) h)
  obtain ⟨Vlim,sm,dv,sharp,ζ,trace⟩ := run s (1/128) (1/2) (by norm_num) (by norm_num) (by norm_num)
    _ _ _ (residual g) bg ed ee (cubic_smooth.add su).contDiffOn (normal_smooth.add sv).contDiffOn
    (scalar_smooth.add sw).contDiffOn he es (fun x hx => (guard x (sub hx)).1)
    (fun x hx => (guard x (sub hx)).2.1) (fun x hx => (guard x (sub hx)).2.2)
  let b : Solution M G H s _ _ _ (residual g) := ⟨_,Vlim,ζ,trace,trace_certificate trace sharp,sm,dv⟩
  apply issued_of_candidate (c:=b)
  let O := Metric.ball (0:T) (1/100)
  have subO : O ⊆ inputBall := Metric.ball_subset_ball (by norm_num)
  have hB := ChosenTraceGeometry.near_smooth b (R:=1/100) (by norm_num)
    (cubic_smooth.add su).contDiffOn (normal_smooth.add sv).contDiffOn
    (scalar_smooth.add sw).contDiffOn (fun i => (he i i).mono subO)
    (fun x hx => (guard x (sub (subO hx))).1) (fun x hx => (guard x (sub (subO hx))).2.1)
  exact component_smooth b (scalar_smooth.add sw).contDiffOn hB

#print axioms stages
#print axioms metric_law
end
end Schlafli.ChosenStageSolver