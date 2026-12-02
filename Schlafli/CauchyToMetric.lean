import Schlafli.MovingSection
import Schlafli.MovingMetricIdentity

set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
namespace Schlafli.CauchyToMetric
open Matrix ThreeMovingPencil MovingEvolution ParameterVariation
open MovingMetricIdentity
noncomputable section

abbrev Inf := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
def state (s : ℝ) (u : T → T) (v : T → N) (f : T → T) (H : T → J3) (x : T) :=
  recover (actualJet s u v x) (f (MovingSection.coords x)) (MovingSection.jac (f ∘ MovingSection.coords) x) (H x)
def hor (b : Six → ℝ) : T := fun j => b (.inl j)
def vert (b : Six → ℝ) : N := ![b (.inr 0),b (.inr 1)]
theorem pack_split (b : Six → ℝ) : pack (hor b) (vert b) (b (.inr 2)) = b := by
  funext i; cases i with
  | inl i => rfl
  | inr i => fin_cases i <;> rfl

private theorem jac_same {X : T → T} {x : T} (h : DifferentiableAt ℝ X x) :
  MovingMetricIdentity.jac X x = MovingSection.jac X x := by
  ext i j
  have hh := (hasFDerivAt_apply (𝕜:=ℝ) j (X x)).comp x h.hasFDerivAt
  exact congrArg (fun L : T →L[ℝ] ℝ => L (basis i)) hh.fderiv

/-- The only equation supplied is the normalized three-component Cauchy equation
on the open set. Its explicit reconstruction has the prescribed derivative in
each of the six independent entries of the original nonlinear metric operator. -/
theorem six_of_cauchy {s : ℝ} {u : T → T} {v : T → N} {f : T → T} (w : T → ℝ)
    (H : T → J3) {D : Set T} (op : IsOpen D)
    (hu : ContDiff ℝ Inf u) (hv : ContDiff ℝ Inf v) (hf : ContDiff ℝ Inf f)
    (hreg : ∀ q, ContDiffOn ℝ Inf (fun x => state s u v f H x q) D)
    (hp : ∀ x ∈ D, 2 < (pivot (actualJet s u v x)).det)
    (ht : ∀ x ∈ D, 4 < (time (actualJet s u v x)).det)
    (ev : ∀ x ∈ D, let z := actualJet s u v x; let Y := MovingSection.jac f (MovingSection.coords x)
      Y 0 = normalized z (1,0) *ᵥ Y 1 + normalized z (0,1) *ᵥ Y 2 +
        safeInv (time z) *ᵥ force z (f (MovingSection.coords x)) (H x)) :
    let b := state s u v f H
    ∀ x ∈ D, ∀ i j : I, i ≤ j → HasDerivAt (fun t : ℝ =>
      ThreeParameterMap.reducedMap s (fun y => u y+t • hor (b y)) (fun y => v y+t • vert (b y))
        (fun y => w y+t*(-2*(1+s*w y)*b y (.inr 2))) x (basis i) (basis j))
      (2*(1+s*w x)*H x i j) 0 := by
  dsimp only
  let b := state s u v f H
  let X := f ∘ MovingSection.coords
  have sd (q : Six) : ContDiffOn ℝ Inf (fun x => b x q) D := hreg q
  have fx : ContDiff ℝ Inf X := hf.comp MovingSection.coords.contDiff
  have rows (x : T) (hx : x ∈ D) :
      pivot (actualJet s u v x) *ᵥ b x = inputs (X x) (MovingMetricIdentity.jac X x) (H x) ∧
      remaining (actualJet s u v x) *ᵥ b x = (1/2:ℝ) • off3 (MovingMetricIdentity.jac X x) - normalOff (H x) := by
    rw [jac_same (fx.differentiable (by simp [Inf]) x)]
    exact MovingSection.physical_rows _ _ _ _ (hf.differentiable (by simp [Inf]) _) (hp x hx) (ht x hx) (ev x hx)
  intro x hx
  have hd (i : Six) : DifferentiableAt ℝ (fun y => b y i) x :=
    ((sd i).differentiableOn (by simp [Inf]) x hx).differentiableAt (op.mem_nhds hx)
  have hA : DifferentiableAt ℝ (fun y => hor (b y)) x :=
    differentiableAt_pi.mpr fun i => hd (.inl i)
  have hB : DifferentiableAt ℝ (fun y => vert (b y)) x := by
    apply differentiableAt_pi.mpr; intro i; fin_cases i
    · exact hd (.inr 0)
    · exact hd (.inr 1)
  apply six_entries ((hu.of_le (show (2 : WithTop ℕ∞) ≤ Inf from WithTop.coe_le_coe.mpr le_top)).contDiffAt) ((hv.of_le (show (2 : WithTop ℕ∞) ≤ Inf from WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    hA hB X w (fun y => b y (.inr 2)) H
  · filter_upwards [op.mem_nhds hx] with y hy
    rw [pack_split]; exact (rows y hy).1
  · rw [pack_split]; exact (rows x hx).2


#print axioms six_of_cauchy
end
end Schlafli.CauchyToMetric






