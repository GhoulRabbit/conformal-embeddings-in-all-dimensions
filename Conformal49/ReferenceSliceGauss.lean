import Conformal49.ReferenceSliceMetric
import Conformal49.ReferenceFlags

/-! Check all central Gauss hypotheses for the paper's named five forms
and the true slice metric of the sheared four-dimensional background. -/
namespace Conformal49.ReferenceSliceMetric
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeEquation
open LongCubic (Tri Symmetric)
open LongThreeNormalize (form mixed MixedGauss)
open LongThreeRealization (NormalGauss)
open LongSurfaceCK (D dx dt dirA)
open Schlafli.DirectionalJetWords (dir)
open ReferenceFrame (transformed)
open scoped ContDiff Topology

private theorem gamma_rate (g : Ambient) (h : Normalized g) (i j : Fin 2) (a : Z) :
    dir a (g.gamma i j) 0 =
      (dir a (dir (sp i) (g.mixed j)) 0 + dir a (dir (sp j) (g.mixed i)) 0 -
        dir a (dir t (g.tangent i j)) 0)/2 := by
  let f := dir (sp i) (g.mixed j) + dir (sp j) (g.mixed i) - dir t (g.tangent i j)
  have u := dirA (h.mixedA j) (sp i)
  have v := dirA (h.mixedA i) (sp j)
  have w := dirA (h.tangentA i j) t
  have fA := (u.add v).sub w
  have eq : g.gamma i j = f * fun _ => (2:ℝ)⁻¹ := by
    funext z
    simp [Ambient.gamma,LongShear.gamma,f,sp,t,LongShear.sp,LongShear.tm,div_eq_mul_inv]
  calc
    _ = dir a f 0 / 2 := by
      rw [eq,LongThreePullback.dmul fA analyticAt_const]
      simp [dir,div_eq_mul_inv,f]
    _ = _ := by
      simp only [f,LongThreePullback.dsub (u.add v) w a,LongThreePullback.dadd u v a]

private theorem seed_gamma (T : Tri Z) (s : Symmetric T) (a : Z) (i j : Fin 2) :
    dir a ((ambient T).gamma i j) 0 = -(if i=j then 1 else 0) * ((3/4:ℝ)*quad a t) := by
  rw [gamma_rate _ (normalized T s)]
  change (dir a (dir (sp i) (field T j.castSucc 2)) 0 + dir a (dir (sp j) (field T i.castSucc 2)) 0 -
    dir a (dir t (field T i.castSucc j.castSucc)) 0)/2 = _
  rw [(jets T s j.castSucc 2).second,(jets T s i.castSucc 2).second,(jets T s i.castSucc j.castSucc).second]
  have n (k : Fin 2) : k.castSucc ≠ (2:Fin 3) := Fin.ne_of_lt (Fin.castSucc_lt_last k)
  simp only [if_neg (n i),if_neg (n j),Fin.castSucc_inj,zero_mul,zero_add]
  ring

theorem plane_curvature (T : Tri Z) (s : Symmetric T) : (ambient T).slice.curvature 0 = -3/2 := by
  let h := normalized T s
  have an : (ambient T).slice.analytic 0 :=
    ⟨traceA (h.tangentA 0 0),traceA (h.tangentA 0 1),traceA (h.tangentA 1 1)⟩
  have dd (i j : Fin 2) (a b : D) :
      dir a (dir b (LongThreeMetric.trace ((ambient T).tangent i j))) 0 =
        (if i=j then 1 else 0) * ((3/2:ℝ)*quad (a,0) (b,0)) :=
    (LongThreePullback.trace_second (h.tangentA i j) a b).trans (by
      simpa only [Fin.castSucc_inj] using (jets T s i.castSucc j.castSucc).second (a,0) (b,0))
  rw [LongThreePullback.curvature_formula _ an]
  simp only [Ambient.slice,dd]
  norm_num [quad,x₁,x₂,x₃,dx,dt]

theorem mixed_rate_zero (T : Tri Z) (s : Symmetric T) (i j k : Fin 2) :
    dir (sp k) ((ambient T).gamma i j) 0 = 0 := by
  rw [seed_gamma T s]
  simp [quad,x₁,x₂,x₃,sp,t]

theorem transverse_curvature (T : Tri Z) (s : Symmetric T) (i j : Fin 2) :
    curvature (ambient T) i j 0 = (-3/2:ℝ)*(if i=j then 1 else 0) := by
  unfold curvature
  rw [seed_gamma T s]
  change _ - dir (sp i) (dir (sp j) (field T 2 2)) 0 / 2 = _
  rw [(jets T s 2 2).second]
  fin_cases i <;> fin_cases j <;> norm_num [quad,x₁,x₂,x₃,axis,sp,t,dx,dt]

abbrev B := transformed 0 0
abbrev K := transformed 0 1
abbrev L := transformed 1 1
abbrev P := transformed 0 2
abbrev Q := transformed 1 2
abbrev R := transformed 2 2
private def hor (i : Fin 2) : Fin 4 := i.castSucc.castSucc
private theorem horizontal (i j : Fin 2) : form B K L i j = transformed (hor i) (hor j) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact ReferenceFrame.transformed_sym 0 1
  · rfl
private theorem cross (i : Fin 2) : mixed P Q i = transformed (hor i) 2 := by fin_cases i <;> rfl

private abbrev M := Schlafli.RealGauss.SymForm
private theorem perpendicular (i : Fin 2) : (1:M) (hor i) 2 = 0 := by fin_cases i <;> rfl
private theorem delta (i j : Fin 2) : (1:M) (hor i) (hor j) = (if i=j then 1 else 0) := by simp [Matrix.one_apply,hor]

theorem tangential_gauss (T : Tri Z) (s : Symmetric T) : (ambient T).slice.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K := by
  have h := ReferenceFrame.gauss 0 1 0 1
  rw [ReferenceFrame.transformed_sym 1 0] at h
  rw [plane_curvature T s]
  simpa [Matrix.one_apply] using h.symm

theorem mixed_gauss (T : Tri Z) (s : Symmetric T) : MixedGauss (ambient T) B K L P Q := by
  intro i j k
  have h := ReferenceFrame.gauss (hor i) (hor k) (hor j) 2
  simp only [perpendicular,mul_zero,zero_mul,sub_zero] at h
  rw [mixed_rate_zero T s,mixed_rate_zero T s,horizontal,horizontal,cross,cross,
    dotProduct_comm (transformed (hor k) (hor j)) (transformed (hor i) 2)]
  linarith only [h]

theorem normal_gauss (T : Tri Z) (s : Symmetric T) : NormalGauss (ambient T) B K L P Q R := by
  intro i j
  have h := ReferenceFrame.gauss (hor i) 2 (hor j) 2
  rw [ReferenceFrame.transformed_sym 2 (hor j),perpendicular,zero_mul,sub_zero,delta] at h
  have one : (1:M) 2 2 = 1 := rfl
  rw [one,mul_one] at h
  rw [transverse_curvature T s,horizontal,cross,cross]
  exact h.symm

/-- The paper's five forms yield its eight-dimensional analytic isometric
Cauchy slice for every symmetric fourth-coordinate cubic normalization. -/
theorem reference_slice
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec 7))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (LongThreeCK.State (Vec 8))))
    (T : Tri Z) (s : Symmetric T) :
    LongThreeRealization.Realized (ambient T) B K L P Q R :=
  LongThreeCoordinates.three ck₁ ck₂ _ B K L P Q R (normalized T s)
    (fun i j => field_sym T i.castSucc j.castSucc) ReferenceFrame.plane_rank
    (tangential_gauss T s) (mixed_gauss T s) (normal_gauss T s)

end
end Conformal49.ReferenceSliceMetric
