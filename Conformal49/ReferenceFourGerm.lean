import Conformal49.ReferenceFourPure
import Conformal49.ReferenceFourCenterData

/-! The analytic solution has the prescribed full second jet at the
center and induces the scaled metric on the same four-dimensional open set. -/
namespace Conformal49.ReferenceFourGerm
noncomputable section
open Set Filter LongGram
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open CKFirstOrder (Fields axis)
open CKNormalForm (I A time spatial)
open ReferenceFourMixed (g normal)
open ReferenceFourCenterData (tangent)
open ReferenceFourTraces (position Trace)
open ReferenceFourRows (one two scaled Eqn)
open ReferenceFourCubic (chosen symmetric)
open ReferenceFourInduced (Induced)
open Schlafli.DirectionalJetWords (dir swap)
open scoped ContDiff Topology


theorem germ
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec 7))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (LongThreeCK.State (Vec 8))))
    (ck₃ : CKProlongation.ZeroDataCK 3 (CKProlongation.Aug 3 CKFirstOrder.State)) :
    ∃ O G u, Model O G u := by
  obtain ⟨V,F,v,r,D,O,w,oo,oz,wa,trace,eqs⟩ :=
    ReferenceFourEvolution.evolution ck₁ ck₂ ck₃ chosen symmetric
  have hga : ∀ᶠ z in 𝓝 (0:Domain), ∀ i j, AnalyticAt ℝ (g i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (ReferenceFourMetric.normalized chosen symmetric i j).1.eventually_analyticAt
  have nv : ∀ᶠ p in 𝓝 (0:Domain), p.1∈V := continuous_fst.continuousAt.tendsto.eventually (D.1.1.mem_nhds D.1.2.1)
  have near : ∀ᶠ p in 𝓝 (0:Domain), p∈O ∧ p.1∈V ∧ ∀ i j, AnalyticAt ℝ (g i j) p :=
    Filter.Eventually.and (oo.mem_nhds oz) (nv.and hga)
  obtain ⟨ρ,hρ,inside⟩ := Metric.mem_nhds_iff.mp near
  let S := Metric.ball (0:LongThreeCartesian.X) ρ
  let T := Metric.ball (0:ℝ) ρ
  let W := S ×ˢ T
  have op : IsOpen W := Metric.isOpen_ball.prod Metric.isOpen_ball
  have s₀ : 0∈S := Metric.mem_ball_self hρ
  have t₀ : 0∈T := Metric.mem_ball_self hρ
  have w₀ : (0:Domain)∈W := ⟨s₀,t₀⟩
  have inc (z : Domain) (h : z∈W) := inside (show dist z 0 < ρ from max_lt h.1 h.2)
  have sub : S⊆V := fun y hy => (inc (y,0) ⟨hy,t₀⟩).2.1
  have ana (k) (z) (hz : z∈W) := wa k z (inc z hz).1
  have ga (i j) (z) (hz : z∈W) := (inc z hz).2.2 i j
  have tr : Trace w F v r S := fun x hx => trace x (inc (x,0) ⟨hx,t₀⟩).1
  have ev (z) (hz : z∈W) : Eqn g w z := eqs z (inc z hz).1
  have induced := ReferenceFourInduced.on_cylinder (ReferenceFourMetric.symmetric chosen) D Metric.isOpen_ball
    Metric.isOpen_ball (convex_ball (0:ℝ) ρ).isPreconnected t₀ sub ana ga tr ev
  have C := ReferenceFourCenterData.data Metric.isOpen_ball s₀ sub D (fun k y hy => ana k (y,0) ⟨hy,t₀⟩) tr
  obtain ⟨f₄,u₄⟩ := ReferenceFourPure.pure_jet op w₀ ana ga D C (ev 0 w₀)
  have pa (z) (hz : z∈W) := ReferenceFourInduced.analytic_position (fun k => ana k z hz)
  have d (z) (hz : z∈W) (i : I) := ReferenceFourInduced.deriv_position (fun k => ana k z hz) i
  have dd (i j) := ReferenceFourInduced.hessian_position op ana w₀ i j
  refine ⟨W,position w,w 9,op,w₀,pa,ana 9,?_,C.position_zero,fun i => (d _ w₀ i).trans (C.tangent_first i),?_,
    C.log_zero,C.log_first,?_⟩
  · intro p hp i j; rw [d p hp,d p hp]; exact induced p hp i j
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (dd time time).trans f₄
      | cast j =>
        rw [swap (pa 0 w₀).contDiffAt,ReferenceFrame.transformed_sym (Fin.last 3) j.castSucc]
        exact (dd (spatial j) time).trans (C.mixed_second j)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (dd (spatial i) time).trans (C.mixed_second i)
      | cast j => exact (dd (spatial i) (spatial j)).trans (C.space_second i j)
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa only [← ReferenceFourRows.axes_t] using u₄
      | cast j =>
        rw [swap (ana 9 0 w₀).contDiffAt]
        simpa only [← ReferenceFourRows.axes_t,← ReferenceFourRows.axes_sp j] using C.log_mixed j
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [← ReferenceFourRows.axes_t,← ReferenceFourRows.axes_sp i] using C.log_mixed i
      | cast j => simpa only [← ReferenceFourRows.axes_sp i,← ReferenceFourRows.axes_sp j] using C.log_space i j

end
end Conformal49.ReferenceFourGerm
