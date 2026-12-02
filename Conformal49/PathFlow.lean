import Conformal49.PathComposition
import Conformal49.TimeIntegration
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units

/-! Simultaneously varying the initial point and duration in the trajectory equation.
All derivatives are taken in the uniform norm on the same compact time interval. -/
namespace Conformal49.PathFlow
open Set Filter
open PathComposition TimeIntegration
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A smooth inverse on one open set for every order of differentiation. -/
theorem inverse_patch {F : E → E} (hs : ContDiff ℝ ∞ F) (x : E) (e : E ≃L[ℝ] E)
    (df : HasFDerivAt F e.toContinuousLinearMap x) :
    ∃ (U : Set E) (g : E → E), IsOpen U ∧ F x ∈ U ∧ g (F x) = x ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ z ∈ U, F (g z) = z ∧ IsUnit (fderiv ℝ F (g z)) := by
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let c := hs.contDiffAt.toPartialHomeomorph F df one
  have cx : x ∈ c.source := hs.contDiffAt.mem_toPartialHomeomorph_source df one
  have fx : F x ∈ c.target := hs.contDiffAt.image_mem_toPartialHomeomorph_target df one
  have back : c.symm (F x) = x := c.left_inv cx
  have ce := c.continuousAt_symm fx
  have good : {w | IsUnit (fderiv ℝ F w)} ∈ 𝓝 x := by
    apply (Units.isOpen.preimage (hs.continuous_fderiv one)).mem_nhds
    change IsUnit (fderiv ℝ F x)
    rw [df.fderiv]; exact e.toUnit.isUnit
  rw [← back] at good
  obtain ⟨U,sub,uo,center⟩ := mem_nhds_iff.mp (inter_mem (c.open_target.mem_nhds fx) (ce.tendsto good))
  refine ⟨U,c.symm,uo,center,back,?_,fun z hz => ⟨c.right_inv (sub hz).1,(sub hz).2⟩⟩
  intro z hz
  obtain ⟨w,hw⟩ : IsUnit (fderiv ℝ F (c.symm z)) := (sub hz).2
  let v := ContinuousLinearEquiv.unitsEquiv ℝ E w
  have hv : v.toContinuousLinearMap = fderiv ℝ F (c.symm z) := hw
  apply (c.contDiffAt_symm (f₀' := v) (sub hz).1 _ (hs.contDiffAt (x := c.symm z))).contDiffWithinAt
  rw [hv]
  exact (hs.differentiable one _).hasFDerivAt

variable [ProperSpace E]

def integralVelocity (f : E → E) (cf : Continuous f) (v : Paths E) : Paths E :=
  (integralOp (E := E)) (post f cf v)

def residual (f : E → E) (cf : Continuous f) (z : ℝ × Paths E) : ℝ × Paths E :=
  (z.1,z.2 - z.1 • integralVelocity f cf z.2)

private theorem velocity_smooth {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (integralVelocity f hf.continuous) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Paths E) (F := Paths E) integralOp).comp (post_smooth hf)

private theorem residual_smooth {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (residual f hf.continuous) := contDiff_fst.prodMk (contDiff_snd.sub
      (contDiff_fst.smul ((velocity_smooth hf).comp contDiff_snd)))

theorem residual_derivative {f : E → E} (hf : ContDiff ℝ ∞ f) (z : ℝ × Paths E) :
    HasFDerivAt (residual f hf.continuous)
      ((ContinuousLinearMap.fst ℝ ℝ (Paths E)).prod
        ((ContinuousLinearMap.snd ℝ ℝ (Paths E)) -
          (z.1 • ((fderiv ℝ (integralVelocity f hf.continuous) z.2).comp
            (ContinuousLinearMap.snd ℝ ℝ (Paths E))) +
           (ContinuousLinearMap.fst ℝ ℝ (Paths E)).smulRight (integralVelocity f hf.continuous z.2)))) z :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hasFDerivAt_fst.smul
    (((velocity_smooth hf).differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd)))

private theorem initial_equivalence {f : E → E} (hf : ContDiff ℝ ∞ f) (v : Paths E) :
    ∃ e : (ℝ × Paths E) ≃L[ℝ] ℝ × Paths E,
      HasFDerivAt (residual f hf.continuous) e.toContinuousLinearMap (0,v) := by
  let a := integralVelocity f hf.continuous v
  let e := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ (Paths E))
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (-a))
  refine ⟨e,?_⟩
  have h := residual_derivative hf ((0:ℝ),v)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · rfl
  · change z.2 + z.1 • (-a) = z.2 - ((0:ℝ) • _ + z.1 • a)
    simp [sub_eq_add_neg]

/-- An entire trajectory on the unit interval, jointly smooth in the duration
and starting point. The neighborhood is chosen once for all derivative orders. -/
theorem local_path_family {f : E → E} (hf : ContDiff ℝ ∞ f) (y₀ : E) :
    ∃ (U : Set (ℝ × E)) (paths : ℝ × E → Paths E), IsOpen U ∧ (0,y₀) ∈ U ∧
      ContDiffOn ℝ ∞ paths U ∧ ∀ z ∈ U,
        paths z = constantPath z.2 + z.1 • integralVelocity f hf.continuous (paths z) ∧
        IsUnit (fderiv ℝ (residual f hf.continuous) (z.1,paths z)) := by
  let c := (constantPath (E := E)) y₀
  let F := residual f hf.continuous
  have init : F (0,c) = (0,c) := by simp [F,residual]
  obtain ⟨e,df⟩ := initial_equivalence hf c
  obtain ⟨V,g,vo,inc,_,gs,eqn⟩ := inverse_patch (residual_smooth hf) (0,c) e df
  let b (z : ℝ × E) := (z.1,(constantPath (E := E)) z.2)
  have bs : ContDiff ℝ ∞ b := contDiff_fst.prodMk
    ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := Paths E) constantPath).comp contDiff_snd)
  have bc : b (0,y₀) ∈ V := by
    change ((0:ℝ),c) ∈ V
    rw [← init]
    exact inc
  let U := b ⁻¹' V
  let paths (z : ℝ × E) := (g (b z)).2
  have ps : ContDiffOn ℝ ∞ paths U := contDiffOn_snd.comp (gs.comp bs.contDiffOn (fun _ h => h))
    (fun _ _ => mem_univ _)
  refine ⟨U,paths,vo.preimage bs.continuous,bc,ps,?_⟩
  intro z hz
  obtain ⟨identity,unit⟩ := eqn (b z) hz
  have ident : F (g (b z)) = b z := identity
  have fst := congrArg Prod.fst ident
  have decomp : g (b z) = (z.1,paths z) := Prod.ext fst rfl
  rw [decomp] at ident unit
  have snd := congrArg Prod.snd ident
  change paths z - z.1 • integralVelocity f hf.continuous (paths z) = constantPath z.2 at snd
  exact ⟨sub_eq_iff_eq_add.mp snd,unit⟩

end
end Conformal49.PathFlow
