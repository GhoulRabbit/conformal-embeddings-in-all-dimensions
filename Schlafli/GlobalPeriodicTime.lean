import Schlafli.GlobalPeriodicInput

namespace Schlafli.GlobalPeriodicTime
open Set Filter Topology PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SpatialJetGradient DifferentiatedGalerkinData GlobalPeriodicInput MeasureTheory
open scoped Topology ContDiff Interval
noncomputable section

def dt (F : R → ℂ) (p : R) : ℂ := deriv (fun t => F (t,p.2)) p.1

private theorem time_point (F : R → ℂ) (h : Differentiable ℝ (pull F)) (p : P) :
    HasDerivAt (fun r => F (r,dx p.2)) (fderiv ℝ (pull F) p (1,0,0)) p.1 := by
  let l := fun r : ℝ => (r,p.2)
  have ls : HasDerivAt l (1,0,0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2)
  exact (h p).hasFDerivAt.comp_hasDerivAt p.1 ls

theorem dt_smooth (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) : ContDiff ℝ ∞ (pull (dt F)) := by
  have e : pull (dt F) = fun p => fderiv ℝ (pull F) p (1,0,0) :=
    funext fun p => (time_point F (h.differentiable (by simp)) p).deriv
  rw [e]; exact (h.fderiv_right (by simp : (∞:WithTop ℕ∞)+1≤∞)).clm_apply contDiff_const

def atTime (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) (t : ℝ) : Field :=
  ⟨fun x => F (t,x),(open_chart.continuous_comp_iff.mp h.continuous).comp (continuous_const.prodMk continuous_id)⟩

private theorem time_cont (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) : Continuous (atTime F h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact open_chart.continuous_comp_iff.mp h.continuous

theorem time_deriv (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) (r : ℝ) :
    HasDerivAt (atTime F h) (atTime (dt F) (dt_smooth F h) r) r := by
  let G := atTime (dt F) (dt_smooth F h)
  have c := time_cont (dt F) (dt_smooth F h)
  have dh (x : Space) (s : ℝ) : HasDerivAt (fun t => F (t,x)) (dt F (s,x)) s := by
    obtain ⟨p,hp⟩ := open_chart.surjective (s,x)
    have e := time_point F (h.differentiable (by simp)) p
    have time : p.1=s := congrArg Prod.fst hp
    have xx : dx p.2=x := congrArg Prod.snd hp
    rw [time,xx] at e; exact e.differentiableAt.hasDerivAt
  have iden (t : ℝ) : atTime F h t = atTime F h 0 + ∫ s in (0:ℝ)..t, G s := by
    ext x
    have m := (ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).intervalIntegral_comp_comm (c.intervalIntegrable (μ:=volume) 0 t)
    have val := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s∈Set.uIcc 0 t) => dh x s)
      (((ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).continuous.comp c).intervalIntegrable 0 t)
    change F (t,x)=F (0,x)+(∫ s in (0:ℝ)..t,G s) x
    rw [show (∫ s in (0:ℝ)..t,G s) x = ∫ s in (0:ℝ)..t,(G s) x from m.symm]
    change F (t,x)=F (0,x)+∫ s in (0:ℝ)..t,dt F (s,x)
    rw [val]; abel
  rw [funext iden]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ:=volume) 0 r)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add _

/-- Smoothness of the ordinary global periodic function gives smooth dependence
in the uniform norm on the entire torus. -/
theorem time_smooth (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) : ContDiff ℝ ∞ (atTime F h) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (time_cont F h)
  | succ n ih =>
    rw [show ((n+1:ℕ):WithTop ℕ∞)=(n:WithTop ℕ∞)+1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun r => (time_deriv F h r).differentiableAt,by simp,?_⟩
    rw [show deriv (atTime F h)=atTime (dt F) (dt_smooth F h) from funext fun r => (time_deriv F h r).deriv]
    exact ih _ (dt_smooth F h)

theorem slice_smooth (a b : ℝ) (ab : a≤b) (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) :
    ContDiffOn ℝ Order (slice ab (family a b F h [])) (Icc a b) := by
  apply (time_smooth F h).contDiffOn.congr
  intro t ht; ext x
  change F ((projIcc a b ab t).val,x)=F (t,x)
  rw [projIcc_of_mem ab ht]

#print axioms slice_smooth
end
end Schlafli.GlobalPeriodicTime