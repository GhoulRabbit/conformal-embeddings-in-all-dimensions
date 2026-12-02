import Schlafli.SeedFourierBallInverse
import Schlafli.ChosenTraceGeometry

namespace Schlafli.ChosenRawUpdate
open Set Filter ParameterVariation ThreePolynomialSeed ThreeParameterMap ThreeMovingPencil MovingEvolution
open SeedFourierBallInverse SeedBallTrace CauchyToMetric ConcreteNewtonStage NewtonTorusSmoothing NewtonPhysicalBounds
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 700
set_option maxHeartbeats 600000

def component {M G H s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ} {e}
    (b : Solution M G H s u v w e) (q : Six) (x : T) :=
  ActualReconstructionBounds.scale s w q x * correction s u v w e b.V x q

def extendOne (F : T→ℝ) := SeeleyNewtonTorus.extendData (fun _ _ => F) 0 0

def raw {M G H s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ} {e}
    (b : Solution M G H s u v w e) : Raw :=
  (fun i => extendOne (component b (.inl i)), fun i => extendOne (component b (.inr i.castSucc)),extendOne (component b (.inr 2)))

def read (r : Raw) : State :=
 (fun x i => NewtonFullField.liftedReal (r.1 i) x,fun x i => NewtonFullField.liftedReal (r.2.1 i) x,
  NewtonFullField.liftedReal r.2.2)

theorem read_eq {M G H s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ} {e}
    (b : Solution M G H s u v w e) (hc : ∀ q, ContinuousOn (component b q) SeeleyNewtonTorus.domain)
    (x : T) (hx : x∈smallBall) :
    let c := correction s u v w e b.V x
    (read (raw b)).1 x = hor c ∧ (read (raw b)).2.1 x=vert c ∧
    (read (raw b)).2.2 x= -2*(1+s*w x)*c (.inr 2) := by
  have eq (q) : NewtonFullField.liftedReal (extendOne (component b q)) x = component b q x :=
    SeeleyNewtonTorus.extendData_agrees (fun _ _ => component b q) (fun _ _ => hc q) x hx 0 0
  constructor
  · funext i; change NewtonFullField.liftedReal (extendOne (component b (.inl i))) x=_
    rw [eq]; simp [component,ActualReconstructionBounds.scale,hor]
  constructor
  · funext i; change NewtonFullField.liftedReal (extendOne (component b (.inr i.castSucc))) x=_
    rw [eq]; fin_cases i <;> simp [component,ActualReconstructionBounds.scale,vert]
  · change NewtonFullField.liftedReal (extendOne (component b (.inr 2))) x=_
    rw [eq]; simp [component,ActualReconstructionBounds.scale]

theorem actual_derivative {M G H s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ}
    (g : Data) (cg : ∀ i j, ContinuousOn (g i j) SeeleyNewtonTorus.domain)
    (b : Solution M G H s u v w (residual g)) (hc : ∀ q, ContinuousOn (component b q) SeeleyNewtonTorus.domain)
    (x : T) (hx : x∈smallBall) (p q : T) :
    let D := read (raw b)
    HasDerivAt (fun τ:ℝ => reducedMap s (fun y => u y+τ • D.1 y)
       (fun y => v y+τ • D.2.1 y) (fun y => w y+τ*D.2.2 y) x p q)
      (∑ i,∑ j, g i j x*p i*q j) 0 := by
  let c := correction s u v w (residual g) b.V
  have eq (τ : ℝ) : reducedMap s (fun y => u y+τ • (read (raw b)).1 y)
      (fun y => v y+τ • (read (raw b)).2.1 y) (fun y => w y+τ*(read (raw b)).2.2 y) x p q =
      reducedMap s (fun y => u y+τ • hor (c y)) (fun y => v y+τ • vert (c y))
        (fun y => w y+τ*(-2*(1+s*w y)*c y (.inr 2))) x p q := by
    have hou : (fun y => u y+τ • (read (raw b)).1 y)=ᶠ[𝓝 x](fun y => u y+τ • hor (c y)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; rw [(read_eq b hc y hy).1]
    have hov : (fun y => v y+τ • (read (raw b)).2.1 y)=ᶠ[𝓝 x](fun y => v y+τ • vert (c y)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; rw [(read_eq b hc y hy).2.1]
    unfold reducedMap
    simp only [hou.fderiv_eq,hov.fderiv_eq,(read_eq b hc x hx).2.2,c]
  apply (residual_derivative g cg b hx p q).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall eq

theorem component_smooth {M G H s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ} {e}
    (b : Solution M G H s u v w e) {R : ℝ}
    (hw : ContDiffOn ℝ ∞ w (Metric.ball 0 R))
    (hb : ∀ q, ContDiffOn ℝ ∞ (fun x => correction s u v w e b.V x q) (Metric.ball 0 R)) :
    ∀ q, ContDiffOn ℝ ∞ (component b q) (Metric.ball 0 R) := by
  intro q
  apply ContDiffOn.mul _ (hb q)
  unfold ActualReconstructionBounds.scale
  split <;> first | exact contDiffOn_const | exact contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hw))

#print axioms actual_derivative
end
end Schlafli.ChosenRawUpdate
