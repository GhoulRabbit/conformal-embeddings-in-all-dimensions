import Conformal49.ReferenceFourModel

/-! For the chosen cubic, differentiate the solved nine-row equations.
The three mixed accelerations and the first derivatives of the scalar
velocity have the prescribed values for the actual Cauchy data. -/
namespace Conformal49.ReferenceFourMixed
noncomputable section
open Set Filter LongGram
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open CKFirstOrder (tangentialMetric Fields)
open CKNormalForm (spatial time)
open ReferenceFourMetric (metric)
open ReferenceFourCubic (chosen symmetric cross pure)
open ReferenceSliceMatrix (upper lower fields shape head)
open LongThreeCartesian (X e targetAxis)
open LongThreeSurfaceData (normal3)
open LongSurfaceRealization (append append_dot)
open ReferenceFourEvolution (Data gamma mix tt)
open ReferenceFourTraces (Trace inPlane)
open Schlafli.FourDimAnalyticSlice (Nine sliceMatrix sliceRhs part part_analytic)
open Schlafli.DirectionalJetWords (dir)
open scoped ContDiff Topology
set_option maxRecDepth 6500


private theorem rows_cover (k : Fin 9) : (∃ i, k=upper i) ∨ ∃ s, k=lower s := by
  by_cases h : k.val<3
  · exact Or.inl ⟨⟨k.val,h⟩,rfl⟩
  · refine Or.inr ⟨⟨k.val-3,by omega⟩,Fin.ext ?_⟩
    change k.val=k.val-3+3
    omega

private theorem trace_flat (i j : Fin 4) : fderiv ℝ (ReferenceFourEvolution.trace (g i j)) 0 = 0 := by
  let I := ReferenceFourTraces.includeSlice
  have ca : AnalyticAt ℝ (g i j) (I 0) := by simpa [I] using (ReferenceFourMetric.normalized chosen symmetric i j).1
  change fderiv ℝ ((g i j) ∘ I) 0 = 0
  rw [fderiv_comp _ ca.differentiableAt I.differentiableAt,I.fderiv,I.map_zero,first_zero]
  rfl


private theorem data_root {g : CKFirstOrder.Metric} {v : X → Nine} {r : X → ℝ} {V : Set X}
    (t₀ : tt g 0 = 1) (dtt : fderiv ℝ (tt g) 0 = 0) (near : ∀ᶠ y in 𝓝 (0:X), y∈V)
    (va : AnalyticAt ℝ v 0) (ra : AnalyticAt ℝ r 0) (vz : v 0=0) (pos : 0<r 0)
    (len : ∀ y∈V, (∑ i : Fin 8, (v y i.castSucc)^2) + (r y)^2 = tt g y) (z : 0∈V) :
    r 0 = 1 ∧ fderiv ℝ r 0 = 0 := by
  have l := len 0 z
  rw [vz,t₀] at l
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero,zero_add] at l
  refine ⟨by nlinarith only [l,pos],?_⟩
  exact Schlafli.FourDimAnalyticSlice.root_derivative (fun y (k:Fin 8) => v y k.castSucc) r (tt g) 0
    (fun i => (analyticAt_pi_iff.mp va i.castSucc).differentiableAt) ra.differentiableAt (by funext i; simp [vz])
    pos dtt (near.mono len)

private theorem matrix_analytic (F : X → Vec 8) (g : Fin 3 → Fin 3 → X → ℝ) (fa : AnalyticAt ℝ F 0)
    (ma : ∀ i j, AnalyticAt ℝ (g i j) 0) (i j : Fin 9) :
    AnalyticAt ℝ (fun y => sliceMatrix (fields F) g y i j) 0 := by
  unfold sliceMatrix
  split <;> split
  · exact part_analytic (analyticAt_pi_iff.mp fa _)
  · exact analyticAt_const
  · exact part_analytic (part_analytic (analyticAt_pi_iff.mp fa _))
  · exact ma _ _

private theorem rhs_rate (g : CKFirstOrder.Metric) (F : X → Vec 8) (fa : AnalyticAt ℝ F 0)
    (df : ∀ i, dir (e i) F 0 = targetAxis 5 i)
    (ddf : ∀ i j, dir (e i) (dir (e j) F) 0 = normal3 (shape i j))
    (dm : ∀ i, fderiv ℝ (mix g i) 0 = 0)
    (rate : ∀ a b c, dir (e c) (gamma g a b) 0 = shape a b ⬝ᵥ cross c) (c : Fin 3) (k : Fin 9) :
    fderiv ℝ (fun y => sliceRhs (mix g) (gamma g) y k) 0 (e c) =
      (sliceMatrix (fields F) (tangentialMetric g) 0).mulVec (normal (cross c)) k := by
  obtain ⟨i,rfl⟩ | ⟨s,rfl⟩ := rows_cover k
  · have be : (fun y => sliceRhs (mix g) (gamma g) y (upper i)) = mix g i := funext fun y =>
      ReferenceFourSliceRows.rhs_upper _ _ y i
    rw [be,dm,ContinuousLinearMap.zero_apply,ReferenceFourSliceRows.row_upper _ fa,df,head_norm,perpendicular]
  · let p := (Schlafli.FourDimSeed.slots s).1
    let q := (Schlafli.FourDimSeed.slots s).2
    have be : (fun y => sliceRhs (mix g) (gamma g) y (lower s)) = gamma g p q := funext fun y =>
      ReferenceFourSliceRows.rhs_lower _ _ y s
    rw [be]
    change dir (e c) (gamma g p q) 0 = _
    rw [rate,ReferenceFourSliceRows.row_lower _ fa,ddf,head_norm,norm_last,mul_zero,add_zero,LongThreeRealization.normal3_dot]

private theorem velocity_of (g : CKFirstOrder.Metric) (tt₀ : tt g 0 = 1) (dtt : fderiv ℝ (tt g) 0 = 0)
    (dm : ∀ i, fderiv ℝ (mix g i) 0 = 0) (ma : ∀ i j, AnalyticAt ℝ (tangentialMetric g i j) 0)
    (rate : ∀ a b c, dir (e c) (gamma g a b) 0 = shape a b ⬝ᵥ cross c)
    {F : X → Vec 8} {v : X → Nine} {r V} (D : Data g F v r V) :
    r 0 = 1 ∧ fderiv ℝ r 0 = 0 ∧
    ∀ c : Fin 3, (fun j => dir (e c) (fun y => v y j) 0) = normal (cross c) := by
  have H := D.1
  have z := H.2.1
  have near : ∀ᶠ y in 𝓝 (0:X), y∈V := H.1.mem_nhds z
  have va := D.2.1 0 z
  have vz := D.2.2.2.1
  have eqs := D.2.2.2.2
  obtain ⟨rr,dr⟩ := data_root tt₀ dtt near va (D.2.2.1 0 z) vz (eqs 0 z).2.2.1 (fun y hy => (eqs y hy).2.2.2) z
  refine ⟨rr,dr,?_⟩
  intro c
  apply Schlafli.FourDimAnalyticSlice.solution_derivative (sliceMatrix (fields F) (tangentialMetric g))
    (sliceRhs (mix g) (gamma g)) v (0:X) (e c) (normal (cross c))
  · exact fun i j => (matrix_analytic F _ (H.2.2.1 0 z) ma i j).differentiableAt
  · exact fun j => (analyticAt_pi_iff.mp va j).differentiableAt
  · with_reducible exact (eqs 0 z).1
  · exact vz
  · exact near.mono (fun y hy => (eqs y hy).2.1)
  · exact rhs_rate g F (H.2.2.1 0 z) H.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2 dm rate c

theorem velocity_jets {F : X → Vec 8} {v : X → Nine} {r V} (D : Data g F v r V) :
    r 0 = 1 ∧ fderiv ℝ r 0 = 0 ∧
    ∀ c : Fin 3, (fun j => dir (e c) (fun y => v y j) 0) = normal (cross c) := by
  apply velocity_of g ((value (Fin.last 3) (Fin.last 3)).trans (if_pos rfl))
    (trace_flat _ _) (fun i => trace_flat _ i.castSucc) _ ReferenceFourCubic.gamma_rate D
  intro i j
  have a := (ReferenceFourMetric.normalized chosen symmetric (spatial i) (spatial j)).1
  exact a.comp (f:=fun y : X => (y,(0:ℝ))) (analyticAt_id.prod analyticAt_const)

end
end Conformal49.ReferenceFourMixed
