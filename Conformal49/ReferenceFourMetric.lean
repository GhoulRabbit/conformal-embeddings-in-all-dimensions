import Conformal49.ReferenceSliceGauss
import Conformal49.ReferenceSliceMatrix

/-! The four-dimensional polynomial reference in orthonormal coordinates,
pulled back by the cubic time change. Its central normalization, the
identification of its slice metric, and the noncharacteristic determinant
are all proved for the same map. -/
namespace Conformal49.ReferenceFourMetric
noncomputable section
open Set LongGram LongThreeMetric
open LongThreeCartesian (X Slice e toZ axis3)
open ReferenceSliceMetric (base quad slope field ambient)
open LongCubic (Tri Symmetric cubic)
open LongSurfaceCK (dirA)
open Schlafli.DirectionalJetWords (dir)
open AnalyticMetricConstraints (Domain)
open CKFirstOrder (tangentialMetric)
open ReferenceSliceMatrix (shape fields)
open Schlafli.FourDimAnalyticSlice (sliceMatrix)
open scoped Topology ContDiff

def xyz : Domain →L[ℝ] Z := toZ.comp (ContinuousLinearMap.fst ℝ X ℝ)
def clock : Domain →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ X ℝ
def height (T : Tri Z) (p : Domain) := clock p - cubic T (xyz p)
def scale (T : Tri Z) : Domain → ℝ := fun p => base (xyz p) + (3/4:ℝ)*(height T p * height T p)
def vertical (T : Tri Z) (i : Fin 4) : Domain → ℝ :=
  Fin.lastCases (fun _ => 1) (fun j p => -slope T j (xyz p)) i
def hor (i j : Fin 4) : ℝ := if i=j ∧ i≠Fin.last 3 then 1 else 0
def metric (T : Tri Z) (i j : Fin 4) : Domain → ℝ :=
  scale T * ((fun _ => hor i j) + vertical T i * vertical T j)

private structure CenterJet (f : Domain → ℝ) (v : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  value : f 0 = v
  flat : HasFDerivAt f (0 : Domain →L[ℝ] ℝ) 0

private theorem constant (v : ℝ) : CenterJet (fun _ => v) v :=
  ⟨analyticAt_const,rfl,hasFDerivAt_const v 0⟩
private theorem add {f g : Domain → ℝ} {u v : ℝ} (hf : CenterJet f u) (hg : CenterJet g v) :
    CenterJet (f+g) (u+v) :=
  ⟨hf.analytic.add hg.analytic,congrArg₂ (·+·) hf.value hg.value,by simpa using hf.flat.add hg.flat⟩
private theorem mul {f g : Domain → ℝ} {u v : ℝ} (hf : CenterJet f u) (hg : CenterJet g v) :
    CenterJet (f*g) (u*v) :=
  ⟨hf.analytic.mul hg.analytic,congrArg₂ (·*·) hf.value hg.value,by simpa using hf.flat.mul hg.flat⟩

private theorem scaleJet (T : Tri Z) : CenterJet (scale T) 1 := by
  have b := ReferenceSliceMetric.baseJet
  have ba : AnalyticAt ℝ base (xyz 0) := by simpa only [map_zero] using b.analytic
  have bd : HasFDerivAt base (0 : Z →L[ℝ] ℝ) (xyz 0) := by
    simpa only [map_zero,b.first] using b.analytic.differentiableAt.hasFDerivAt
  have cb : CenterJet (fun p => base (xyz p)) 1 :=
    ⟨ba.comp (xyz.analyticAt 0),by simp [b.value],by simpa using bd.comp 0 xyz.hasFDerivAt⟩
  have ha : AnalyticAt ℝ (height T) 0 :=
    (clock.analyticAt 0).sub ((LongCubic.analytic_cubic T (xyz 0)).comp (xyz.analyticAt 0))
  have hz : height T 0 = 0 := by simp [height,cubic]
  have sq : CenterJet (height T * height T) 0 :=
    ⟨ha.mul ha,by simp [hz],by simpa [hz] using ha.differentiableAt.hasFDerivAt.mul ha.differentiableAt.hasFDerivAt⟩
  simpa only [mul_zero,add_zero] using add cb (mul (constant (3/4)) sq)

private theorem verticalJet (T : Tri Z) (s : Symmetric T) (i : Fin 4) :
    CenterJet (vertical T i) (if i=Fin.last 3 then 1 else 0) := by
  induction i using Fin.lastCases with
  | last => simpa only [vertical,Fin.lastCases_last,if_pos rfl] using constant 1
  | cast i =>
    rw [if_neg (Fin.castSucc_ne_last i)]
    have sa := dirA (LongCubic.analytic_cubic T (xyz 0)) (axis3 i)
    have fd : fderiv ℝ (slope T i) 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro b
      change dir b (dir (axis3 i) (cubic T)) 0 = 0
      rw [LongCubic.second T s]
      simp
    have d : HasFDerivAt (slope T i) (0 : Z →L[ℝ] ℝ) (xyz 0) := by
      have a := (dirA (LongCubic.analytic_cubic T (0:Z)) (axis3 i)).differentiableAt.hasFDerivAt
      change HasFDerivAt (slope T i) (fderiv ℝ (slope T i) 0) 0 at a
      simpa only [map_zero,fd] using a
    simp only [vertical,Fin.lastCases_castSucc]
    exact ⟨(sa.comp (xyz.analyticAt 0)).neg,by simp [ReferenceSliceMetric.slope,LongCubic.first T s],
      by simpa using (d.comp 0 xyz.hasFDerivAt).neg⟩

/-- This four-dimensional metric is analytic and normalized to first order. -/
theorem scale_center (T : Tri Z) : AnalyticAt ℝ (scale T) 0 ∧ scale T 0 = 1 ∧ fderiv ℝ (scale T) 0 = 0 :=
  ⟨(scaleJet T).analytic,(scaleJet T).value,(scaleJet T).flat.fderiv⟩

theorem vertical_center (T : Tri Z) (s : Symmetric T) (i : Fin 4) : AnalyticAt ℝ (vertical T i) 0 ∧
    vertical T i 0 = (if i=Fin.last 3 then 1 else 0) ∧ fderiv ℝ (vertical T i) 0 = 0 :=
  ⟨(verticalJet T s i).analytic,(verticalJet T s i).value,(verticalJet T s i).flat.fderiv⟩

theorem symmetric (T : Tri Z) (i j : Fin 4) : metric T i j = metric T j i := by
  by_cases eq : i=j
  · subst j; rfl
  · funext p
    simp [metric,hor,eq,Ne.symm eq,mul_comm]

theorem normalized (T : Tri Z) (s : Symmetric T) (i j : Fin 4) :
    AnalyticAt ℝ (metric T i j) 0 ∧ metric T i j 0 = (if i=j then 1 else 0) ∧
    fderiv ℝ (metric T i j) 0 = 0 := by
  have h := mul (scaleJet T) (add (constant (hor i j)) (mul (verticalJet T s i) (verticalJet T s j)))
  refine ⟨h.analytic,h.value.trans ?_,h.flat.fderiv⟩
  by_cases hi : i=Fin.last 3 <;> by_cases hj : j=Fin.last 3 <;> by_cases ij : i=j <;>
    simp_all [hor]

theorem tangential (T : Tri Z) (i j : Fin 3) (x : X) :
    tangentialMetric (metric T) i j x = field T i j (toZ x) := by
  rw [ReferenceSliceMetric.graph_entry]
  have hh : hor i.castSucc j.castSucc = (if i=j then 1 else 0) := by
    unfold hor
    by_cases h : i=j
    · rw [if_pos ⟨Fin.castSucc_inj.mpr h,Fin.castSucc_ne_last i⟩,if_pos h]
    · rw [if_neg (fun k => h (Fin.castSucc_inj.mp k.1)),if_neg h]
  simp only [tangentialMetric,CKNormalForm.spatial,metric,Pi.mul_apply,Pi.add_apply,hh,
    vertical,Fin.lastCases_castSucc]
  change (base (toZ x) + (3/4:ℝ)*((0-cubic T (toZ x))*(0-cubic T (toZ x)))) *
    ((if i=j then 1 else 0) + (-slope T i (toZ x))*(-slope T j (toZ x))) = _
  unfold base
  ring

private theorem entries (T : Tri Z) : LongThreeCartesian.entry (ambient T) = tangentialMetric (metric T) := by
  funext i j x
  rw [tangential]
  fin_cases i <;> fin_cases j
  all_goals try rfl
  · exact congrFun (ReferenceSliceMetric.field_sym T 0 2) (toZ x)
  · exact congrFun (ReferenceSliceMetric.field_sym T 1 2) (toZ x)

private theorem shapes : LongThreeCartesian.second ReferenceSliceMetric.B ReferenceSliceMetric.K
    ReferenceSliceMetric.L ReferenceSliceMetric.P ReferenceSliceMetric.Q ReferenceSliceMetric.R = shape := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact ReferenceFrame.transformed_sym _ _

/-- Named Cauchy surface and its invertible nine-row matrix for the
actual four-dimensional metric at time zero. -/
theorem surface
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec 7))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (LongThreeCK.State (Vec 8))))
    (T : Tri Z) (s : Symmetric T) :
    ∃ (U : Set X) (F : X → Vec 8), Slice (tangentialMetric (metric T)) shape F U ∧
      (sliceMatrix (fields F) (tangentialMetric (metric T)) 0).det ≠ 0 := by
  obtain ⟨U,F,H⟩ := LongThreeCartesian.cartesian _ _ _ _ _ _ _ (ReferenceSliceMetric.reference_slice ck₁ ck₂ T s)
  rw [entries,shapes] at H
  refine ⟨U,F,H,ReferenceSliceMatrix.regular H (fun i j => ?_)⟩
  rw [tangential,map_zero,Matrix.one_apply]
  exact (ReferenceSliceMetric.jets T s i j).value

end
end Conformal49.ReferenceFourMetric
