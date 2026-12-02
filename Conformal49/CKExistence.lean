import Conformal49.CKVelocity

/-! Return from convergent coefficients to the original analytic Cauchy
problem in physical coordinates. The coefficient-space fixed point follows
the dilation argument of Marc Chaperon, "On the Cauchy-Kowalevski theorem",
Section 2. Here the Banach space is built from multinomially normalized
monomials. It handles all three reference slices at once. -/
namespace Conformal49.CKSeries
noncomputable section
open Set Filter
open scoped Topology ContDiff
open CKProlongation (X Dom ex et)
open Schlafli.DirectionalJetWords (dir)
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def chartL (s : ℝ) : Dom d →L[ℝ] Z d := ContinuousLinearMap.pi fun i => match i with
  | none => ((s^2)^2)⁻¹ • ContinuousLinearMap.snd ℝ (X d) ℝ
  | some j => (s^2)⁻¹ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (X d) ℝ)

def chart (s : ℝ) (x : X d) (p : Dom d) : Z d := chartL s (p-(x,0))

private theorem chart_deriv (s : ℝ) (x : X d) (p : Dom d) :
    HasFDerivAt (chart s x) (chartL s) p := by
  simpa [chart,Function.comp_def] using (chartL (d:=d) s).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜:=ℝ) p).sub_const (x,0))

private theorem chart_analytic (s : ℝ) (x : X d) (p : Dom d) :
    AnalyticAt ℝ (chart s x) p :=
  ((chartL s).analyticAt _).comp (f:=fun y : Dom d => y-(x,0)) (analyticAt_id.sub analyticAt_const)

private theorem chart_time (s : ℝ) : chartL (d:=d) s et = ((s^2)^2)⁻¹ • (Pi.single none 1 : Z d) := by
  funext i
  cases i <;> simp [chartL,et,Pi.single_apply]

private theorem chart_space (s : ℝ) (i : Fin d) :
    chartL s (ex i) = (s^2)⁻¹ • (Pi.single (some i) 1 : Z d) := by
  funext j
  cases j <;> simp [chartL,ex,Pi.single_apply,mul_ite]

theorem zeroData (d : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] :
    CKProlongation.ZeroDataCK d W := by
  intro N x _ hN
  obtain ⟨s,hs,v,hv⟩ := velocity N x hN
  let β := (s^2)^2
  let y := chart s x
  let J := integrate (E:=W) (none : Var d) v
  let u (p : Dom d) := β • evaluation (y p) J
  let p₀ : Dom d := (x,0)
  have yc : y p₀ = 0 := by simp [y,chart,p₀]
  have good := ((chart_analytic s x p₀).continuousAt.tendsto.eventually (yc.symm ▸ hv))
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp good
  let S := Metric.ball x r
  let T := Metric.ball (0:ℝ) r
  have inside (p : Dom d) (hp : p ∈ S ×ˢ T) : p ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (show dist p.1 x < r from hp.1) (show dist p.2 0 < r from hp.2)
  have hz (p : Dom d) (hp : p ∈ S ×ˢ T) := (inc (inside p hp)).1
  have ha (p : Dom d) (hp : p ∈ S ×ˢ T) :
      AnalyticAt ℝ (fun z : Z d => evaluation z J) (y p) :=
    ((ContinuousLinearMap.apply ℝ W J).analyticAt _).comp (evaluation_analytic (hz p hp))
  have derivU (p : Dom d) (hp : p ∈ S ×ˢ T) (e : Dom d) :
      dir e u p = β • fderiv ℝ (fun z : Z d => evaluation z J) (y p) (chartL s e) := by
    have H := (((ha p hp).differentiableAt.hasFDerivAt.comp p (chart_deriv s x p)).const_smul β)
    exact congrArg (fun L : Dom d →L[ℝ] W => L e) H.fderiv
  have du (p : Dom d) (hp : p ∈ S ×ˢ T) :
      dir et u p = evaluation (y p) v := by
    rw [derivU p hp,chart_time,map_smul,eval_deriv (hz p hp),smul_smul,
      show β * ((s^2)^2)⁻¹ = 1 from mul_inv_cancel₀ (by dsimp [β]; positivity),one_smul]
    exact integrate_time (hz p hp) _ _
  have dx (p : Dom d) (hp : p ∈ S ×ˢ T) (i : Fin d) :
      dir (ex i) u p = s^2 • evaluation (y p) (mixed none (some i) v) := by
    rw [derivU p hp,chart_space,map_smul,eval_deriv (hz p hp),smul_smul,
      show β * (s^2)⁻¹ = s^2 by dsimp [β]; field_simp [hs.ne'] <;> ring]
    exact congrArg (fun w : W => s^2 • w) (integrate_space (hz p hp) (by simp) v)
  have tz : (0:ℝ) ∈ T := Metric.mem_ball_self hr
  refine ⟨S,T,u,Metric.isOpen_ball,Metric.mem_ball_self hr,Metric.isOpen_ball,tz,
    (convex_ball (0:ℝ) r).isPreconnected,?_,?_,?_⟩
  · intro p hp
    exact (analyticAt_const (v:=β)).smul ((ha p hp).comp (chart_analytic s x p))
  · intro a ha
    have t0 : y (a,0) none = 0 := by simp [y,chart,chartL]
    change β • evaluation (y (a,0)) (integrate none v) = 0
    rw [integrate_trace (hz (a,0) ⟨ha,tz⟩) t0,smul_zero]
  · intro p hp
    rw [du p hp]
    have Xeq : x + (fun i => s^2 * y p (some i)) = p.1 := by
      funext i
      simp [y,chart,chartL,hs.ne']
    have Teq : (s^2)^2 * y p none = p.2 := by simp [y,chart,chartL,hs.ne']
    have h := (inc (inside p hp)).2
    change evaluation (y p) v = N _ at h
    rw [Xeq,Teq] at h
    simpa only [dx p hp] using h

end
end Conformal49.CKSeries
