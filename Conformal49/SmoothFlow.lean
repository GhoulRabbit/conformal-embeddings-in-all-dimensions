import Conformal49.PathFlow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A local smooth flow, with a joint time-and-initial-point domain. -/
namespace Conformal49.SmoothFlow
open Set Filter
open PathComposition TimeIntegration PathFlow
open scoped Interval Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

private def weighted (v : Paths E) : Paths E :=
  ⟨fun s => (s:ℝ) • v s,continuous_subtype_val.smul v.continuous⟩

/-- The variation of an integral path under dilation of its running time. -/
private theorem time_variation {f : E → E} (hf : ContDiff ℝ ∞ f) {t : ℝ} {y : E} (v : Paths E)
    (eqn : v = constantPath y + t • integralVelocity f hf.continuous v) :
    weighted (post f hf.continuous v) =
      integralVelocity f hf.continuous v +
        t • (fderiv ℝ (integralVelocity f hf.continuous) v) (weighted (post f hf.continuous v)) := by
  let w := post f hf.continuous v
  let D := fderiv ℝ f
  have d := contDiff_infty_iff_fderiv.mp hf
  let A := post D d.2.continuous v
  let a := applyField A (weighted w)
  let b : Paths E := w + t • a
  let u (s : ℝ) := y + t • ∫ s' in (0:ℝ)..s, extend w s'
  have uv (s : Time) : u s = v s := (congrArg (fun p : Paths E => p s) eqn).symm
  have dw (s : ℝ) : HasDerivAt u (t • extend w s) s :=
    (HasDerivAt.const_smul t ((extend_cont w).integral_hasStrictDerivAt 0 s).hasDerivAt).const_add y
  have dg (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivAt (fun z : ℝ => z • f (u z)) (extend b s) s := by
    have deriv := (hasDerivAt_id' s).smul ((d.1 (u s)).hasFDerivAt.comp_hasDerivAt s (dw s))
    apply deriv.congr_deriv
    let z : Time := ⟨s,hs⟩
    have uz : u s = v z := uv z
    simp only [Function.comp_apply]
    rw [uz]
    unfold extend
    rw [projIcc_of_mem zero_le_one hs]
    change s • (D (v z)) (t • w z) + (1:ℝ) • f (v z) = w z + t • D (v z) (s • w z)
    rw [one_smul,map_smul,map_smul,smul_comm s t,add_comm]
    rfl
  have dvel : fderiv ℝ (integralVelocity f hf.continuous) v =
      (integralOp (E := E)).comp (applyField A) :=
    ((integralOp (E := E)).hasFDerivAt.comp v (post_derivative d.1 d.2.continuous v)).fderiv
  rw [dvel]
  have int : ∀ s : Time, (integralOp (E := E)) b s = (weighted w) s := by
    intro s
    have total := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (s:ℝ))
      (f := fun z : ℝ => z • f (u z)) (f' := extend b)
      (fun z hz => dg z (by rw [uIcc_of_le s.2.1] at hz; exact ⟨hz.1,hz.2.trans s.2.2⟩))
      ((extend_cont b).intervalIntegrable ..)
    simpa only [zero_smul,sub_zero,uv s] using total
  have path : (integralOp (E := E)) b = weighted w := ContinuousMap.ext int
  change weighted w = integralOp w + t • integralOp a
  rw [← path]
  exact map_add (integralOp (E := E)) w (t • a) |>.trans (by rw [map_smul])

private theorem time_tangent {f : E → E} (hf : ContDiff ℝ ∞ f) {t : ℝ} {y : E} (v : Paths E)
    (eqn : v = constantPath y + t • integralVelocity f hf.continuous v) :
    fderiv ℝ (residual f hf.continuous) (t,v) (1,weighted (post f hf.continuous v)) = (1,0) := by
  rw [(residual_derivative hf (t,v)).fderiv]
  apply Prod.ext
  · rfl
  · change weighted (post f hf.continuous v) -
      (t • (fderiv ℝ (integralVelocity f hf.continuous) v) (weighted (post f hf.continuous v)) +
      (1:ℝ) • integralVelocity f hf.continuous v) = 0
    rw [one_smul,add_comm,sub_eq_zero]
    exact time_variation hf v eqn

/-- Evaluate a smooth family of whole trajectories at the endpoint without
shrinking its supplied time-and-space domain. -/
theorem endpoint_on {f : E → E} (hf : ContDiff ℝ ∞ f) {U : Set (ℝ × E)}
    {p : ℝ × E → Paths E} (uo : IsOpen U) (sp : ContDiffOn ℝ ∞ p U)
    (eqn : ∀ z ∈ U, p z = constantPath z.2 + z.1 • integralVelocity f hf.continuous (p z) ∧
      IsUnit (fderiv ℝ (residual f hf.continuous) (z.1,p z))) :
    let flow (z : ℝ × E) := p z oneTime
    ContDiffOn ℝ ∞ flow U ∧ (∀ y, (0,y) ∈ U → flow (0,y) = y) ∧ ∀ z ∈ U,
      HasDerivAt (fun t : ℝ => flow (t,z.2)) (f (flow z)) z.1 := by
  let ev := ContinuousMap.evalCLM ℝ (M := E) oneTime
  let flow (z : ℝ × E) := ev (p z)
  have fs : ContDiffOn ℝ ∞ flow U := ev.contDiff.comp_contDiffOn sp
  refine ⟨fs,?_,?_⟩
  · intro y hy
    have eq := (eqn (0,y) hy).1
    simp only [zero_smul,add_zero] at eq
    exact congrArg ev eq
  · rintro ⟨t,y⟩ mem
    obtain ⟨path,unit⟩ := eqn (t,y) mem
    let F := residual f hf.continuous
    let x := p (t,y)
    have line : HasDerivAt (fun s : ℝ => (s,y)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    let v := fderiv ℝ p (t,y) (1,0)
    have dp : HasDerivAt (fun s : ℝ => p (s,y)) v t :=
      ((sp.contDiffAt (uo.mem_nhds mem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t line
    have graph : HasDerivAt (fun s : ℝ => (s,p (s,y))) (1,v) t :=
      (hasDerivAt_id' t).prodMk dp
    have ds := ((residual_derivative hf (t,x)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq t graph rfl
    have same : (fun s : ℝ => (s,(constantPath (E := E)) y)) =ᶠ[𝓝 t]
        (fun s => F (s,p (s,y))) := by
      filter_upwards [line.continuousAt.tendsto (uo.mem_nhds mem)] with s hs
      apply Prod.ext
      · rfl
      · exact ((sub_eq_iff_eq_add.mpr (eqn (s,y) hs).1).symm)
    have fixedLine : HasDerivAt (fun s : ℝ => (s,(constantPath (E := E)) y)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t ((constantPath (E := E)) y))
    have value := (ds.congr_of_eventuallyEq same).unique fixedLine
    obtain ⟨u,hu⟩ := unit
    let l := ContinuousLinearEquiv.unitsEquiv ℝ (ℝ × Paths E) u
    have ident : l.toContinuousLinearMap = fderiv ℝ F (t,x) := hu
    have tangent : (1,v) = ((1:ℝ),weighted (post f hf.continuous x)) := by
      apply l.injective
      change l.toContinuousLinearMap (1,v) = l.toContinuousLinearMap _
      rw [ident]
      exact value.trans (time_tangent hf x path).symm
    have der := ev.hasFDerivAt.comp_hasDerivAt t dp
    apply der.congr_deriv
    rw [show v = weighted (post f hf.continuous x) from congrArg Prod.snd tangent]
    change (1:ℝ) • f (x oneTime) = f (x oneTime)
    exact one_smul _ _

/-- The duration derivative of the endpoint equals the vector field at that
endpoint. The same open domain supports all derivatives in the initial point. -/
theorem local_flow {f : E → E} (hf : ContDiff ℝ ∞ f) (y₀ : E) :
    ∃ (U : Set (ℝ × E)) (flow : ℝ × E → E), IsOpen U ∧ (0,y₀) ∈ U ∧ ContDiffOn ℝ ∞ flow U ∧
      (∀ y, (0,y) ∈ U → flow (0,y) = y) ∧ ∀ z ∈ U,
        HasDerivAt (fun t : ℝ => flow (t,z.2)) (f (flow z)) z.1 := by
  obtain ⟨U,p,uo,ctr,sp,eqn⟩ := local_path_family hf y₀
  exact ⟨U,fun z => p z oneTime,uo,ctr,endpoint_on hf uo sp eqn⟩

end
end Conformal49.SmoothFlow
