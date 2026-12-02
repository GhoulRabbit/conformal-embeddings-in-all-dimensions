import Schlafli.SeedBallTrace
import Schlafli.NewtonFullField
import Schlafli.FourierStageGeometry
import Schlafli.SeeleyDataEnergy

namespace Schlafli.SeedFourierBallInverse
open Set ParameterVariation ThreePolynomialSeed ThreeParameterMap
open ThreeMovingPencil MovingMetricIdentity MovingEvolution
open SeedBallTrace PhysicalChartExtension FourierSeedTube FourierRawJetBounds
open FourierSeedBackground FourierStageGeometry NewtonFourierTail NewtonTorusSmoothing
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxRecDepth 700
set_option maxHeartbeats 800000

def realData (F : Fin 3→Fin 3→Field) (x : T) (i j : Fin 3) := NewtonFullField.liftedReal (F i j) x
def residual (g : ConcreteNewtonStage.Data) := realData (SeeleyNewtonTorus.extendData g)

theorem contains_box {r : ℝ} (hr : 1/128<r) :
    SeeleyNewtonTorus.domain⊆Metric.ball (0:T) r := by
  intro x hx
  have b : ‖x‖≤(1:ℝ)/128 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hx i).1],(hx i).2⟩)
  simpa only [Metric.mem_ball,dist_zero_right] using b.trans_lt hr

theorem source_energy (g : ConcreteNewtonStage.Data) {r : ℝ} (hr : 1/128<r)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (Metric.ball 0 r)) (i j m) :
    Summable (mass m (coeff (SeeleyNewtonTorus.extendData g i j))) := by
  let e := PeriodicLocalExtension.extend (1/128) r 0 (g i j)
  have se : ContDiff ℝ ∞ e := PeriodicLocalExtension.extend_smooth (by norm_num) hr _ _ (hg i j)
  apply SeeleyNewtonTorus.extendData_energy g i j e se _ m
  intro x hx
  exact (PeriodicLocalExtension.extend_eq hr 0 (g i j) x ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    (fun k => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hx k).1],(hx k).2⟩))).symm

theorem residual_on (g : ConcreteNewtonStage.Data)
    (hc : ∀ i j, ContinuousOn (g i j) SeeleyNewtonTorus.domain) {x : T} (hx : x∈smallBall) (i j) :
    residual g x i j=g i j x := SeeleyNewtonTorus.extendData_agrees g hc x hx i j

theorem residual_derivative {M G H s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ}
    (g : ConcreteNewtonStage.Data) (hc : ∀ i j, ContinuousOn (g i j) SeeleyNewtonTorus.domain)
    (b : Solution M G H s u v w (residual g)) {x : T} (hx : x∈smallBall) (p q : T) :
    let B := correction s u v w (residual g) b.V
    HasDerivAt (fun τ:ℝ => reducedMap s (fun y => u y+τ • CauchyToMetric.hor (B y))
      (fun y => v y+τ • CauchyToMetric.vert (B y))
      (fun y => w y+τ*(-2*(1+s*w y)*B y (.inr 2))) x p q)
      (∑ i,∑ j,g i j x*p i*q j) 0 := by
  simpa only [residual_on g hc hx] using b.derivative x hx p q

/-- One uniform tolerance and one set of three PDE constants. A finite Newton
history satisfying the physical H^10 smallness test and the original symmetric
small-domain source give the six-component correction on that very ball. -/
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
    Nonempty (Solution M G H s (cubic+series J τ U) (seedNormal+series J τ V)
        (scalarSeed + fun p => series J τ W p 0) (residual g)) := by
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
  exact ⟨⟨_,Vlim,ζ,trace,trace_certificate trace sharp,sm,dv⟩⟩

#print axioms stages
#print axioms residual_derivative
end
end Schlafli.SeedFourierBallInverse
