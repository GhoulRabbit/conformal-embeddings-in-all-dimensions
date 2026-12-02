import Schlafli.ChosenStageSolver

namespace Schlafli.ChosenOrbitSolver
open Set ParameterVariation ThreePolynomialSeed ThreeParameterMap ConcreteNewtonStage
open MovingMetricIdentity FourierSeedBackground FourierStageGeometry FourierRawJetBounds
open NewtonTorusSmoothing NewtonPhysicalBounds NewtonRealization
open scoped ContDiff
noncomputable section
set_option maxRecDepth 650
set_option maxHeartbeats 800000

def seed : State := (cubic,seedNormal,scalarSeed)

theorem on_orbit (g : Metric) (r s : ℝ) (θ : ℕ→ℝ) (solve : State→Data→Raw) (n : ℕ) :
    let f := rawStep g r s θ solve seed
    orbit g r s θ solve seed n =
      (cubic+series (Finset.range n) θ (fun j => (f j).1),
       seedNormal+series (Finset.range n) θ (fun j => (f j).2.1),
       scalarSeed+fun x => series (Finset.range n) θ (fun j (_ : Fin 1) => (f j).2.2) x 0) := by
  intro f
  rw [←stage_orbit g r s θ solve seed n]
  congr 1
  · funext x i; simp [NashSmoothLimit.stage,seed,update,series,f]
  · congr 1
    · funext x i; simp [NashSmoothLimit.stage,seed,update,series,f]

theorem state_smooth (g : Metric) (r s : ℝ) (θ : ℕ→ℝ) (solve : State→Data→Raw) (n : ℕ) :
    let z := orbit g r s θ solve seed n
    ContDiff ℝ ∞ z.1 ∧ ContDiff ℝ ∞ z.2.1 ∧ ContDiff ℝ ∞ z.2.2 := by
  induction n with
  | zero => exact ⟨cubic_smooth,normal_smooth,scalar_smooth⟩
  | succ n ih =>
    let z := orbit g r s θ solve seed n
    let f := solve z (entries g r s z)
    have comp (F : Field) : ContDiff ℝ ∞ (realLift (θ n) F) := Complex.reCLM.contDiff.comp (lift_smooth (θ n) F)
    exact ⟨ih.1.add (contDiff_pi.mpr (fun i => comp (f.1 i))),
      ih.2.1.add (contDiff_pi.mpr (fun i => comp (f.2.1 i))),ih.2.2.add (comp f.2.2)⟩

private theorem red_smooth {s : ℝ} {z : State}
    (hu : ContDiff ℝ ∞ z.1) (hv : ContDiff ℝ ∞ z.2.1) (hw : ContDiff ℝ ∞ z.2.2) (p q : T) :
    ContDiff ℝ ∞ (fun x => reducedMap s z.1 z.2.1 z.2.2 x p q) := by
  have d {k : ℕ} {F : T→Fin k→ℝ} (hf : ContDiff ℝ ∞ F) (t : T) (i : Fin k) :
      ContDiff ℝ ∞ (fun x => fderiv ℝ F x t i) :=
    (contDiff_apply ℝ ℝ i).comp ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
  unfold reducedMap ParameterBlowup.reduced ThreePolynomialSeed.dot
  repeat' first | exact d hu _ _ | exact d hv _ _ | exact hw | exact contDiff_const | apply ContDiff.mul | apply ContDiff.add

theorem entries_smooth {g : Metric} {r s : ℝ} {z : State} {D : Set T}
    (met : ∀ i j,ContDiffOn ℝ ∞ (fun x => g (r • x) i j) D)
    (hu : ContDiff ℝ ∞ z.1) (hv : ContDiff ℝ ∞ z.2.1) (hw : ContDiff ℝ ∞ z.2.2) (i j) :
    ContDiffOn ℝ ∞ (entries g r s z i j) D := by
  let p := basis i; let q := basis j
  have ok : ContDiffOn ℝ ∞ (fun x => metric g (r • x) p q) D :=
    ContDiffOn.sum (fun l _ => ContDiffOn.sum (fun k _ => ((met l k).mul contDiffOn_const).mul contDiffOn_const))
  have eq : entries g r s z i j = fun x => (metric g (r • x) p q-ThreePolynomialSeed.dot p q)/s-
      reducedMap s z.1 z.2.1 z.2.2 x p q := funext (fun x => defect_apply g r s z x p q)
  rw [eq]; exact ((ok.sub contDiffOn_const).div_const _).sub (red_smooth hu hv hw _ _).contDiffOn

theorem entries_symmetric {g : Metric} {r s : ℝ} (z : State) (x : T)
    (gs : ∀ i j,g (r • x) i j=g (r • x) j i) (i j) :
    entries g r s z i j x=entries g r s z j i x := by
  let p := basis i; let q := basis j
  have gm : metric g (r • x) p q=metric g (r • x) q p := by
    unfold metric
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; rw [gs b a]; ring
  have ds (a b : T) : ThreePolynomialSeed.dot a b=ThreePolynomialSeed.dot b a := by
    unfold ThreePolynomialSeed.dot; ring
  change defect g r s z x p q=defect g r s z x q p
  rw [defect_apply,defect_apply,gm,ds p q]
  unfold reducedMap ParameterBlowup.reduced
  rw [ds p q,ds (fderiv ℝ z.1 x p) q,ds p (fderiv ℝ z.1 x q),ds (fderiv ℝ z.1 x p) (fderiv ℝ z.1 x q)]
  ring

/-- On the actual recursively defined Newton orbit, the stage is selected as a
function only of the current background and the original metric residual. -/
theorem issued :
    ∃ η M G H : ℝ, 0<η ∧ 0≤M ∧ 0≤G ∧ 0≤H ∧
    ∀ (g : Metric) (r s : ℝ) (θ : ℕ→ℝ) (n : ℕ), |s|≤η → (∀ j∈Finset.range n,1≤θ j) →
    let solve := ChosenStageSolver.solve M G H s
    let f := rawStep g r s θ solve seed
    let z := orbit g r s θ solve seed n
    (∀ i,∑ j∈Finset.range n,multiplier 7 * normAt 10 (NewtonTorusSmoothing.smooth (θ j) ((f j).1 i))≤η) →
    (∀ i,∑ j∈Finset.range n,multiplier 7 * normAt 10 (NewtonTorusSmoothing.smooth (θ j) ((f j).2.1 i))≤η) →
    (∑ j∈Finset.range n,multiplier 7 * normAt 10 (NewtonTorusSmoothing.smooth (θ j) (f j).2.2)≤η) →
    ∀ R : ℝ, 1/128<R →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g (r • x) i j) (Metric.ball 0 R)) →
    (∀ x∈SeedBallTrace.smallBall, ∀ i j, g (r • x) i j=g (r • x) j i) →
    ChosenStageSolver.Issued M G H s z (entries g r s z) := by
  obtain ⟨η,M,G,H,hη,hm,hg,hh,run⟩ := ChosenStageSolver.stages
  refine ⟨η,M,G,H,hη,hm,hg,hh,?_⟩
  intro g r s θ n hs hθ solve f z hu hv hw R hr sm sym
  obtain ⟨su,sv,sw⟩ := state_smooth g r s θ solve n
  have done := run (Finset.range n) θ hθ (fun j => (f j).1) (fun j => (f j).2.1)
    (fun j (_ : Fin 1) => (f j).2.2) s hs hu hv hw (entries g r s z) R hr (entries_smooth sm su sv sw) (fun x hx => entries_symmetric z x (sym x hx))
  have eq := on_orbit g r s θ solve n
  change z=_ at eq
  exact eq.symm ▸ done

#print axioms issued
end
end Schlafli.ChosenOrbitSolver
