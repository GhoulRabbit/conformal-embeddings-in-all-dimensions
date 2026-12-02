import Conformal49.LongThreeCartesian

/-! The actual metric on the graph of the cubic time change in the explicit
polynomial conformal background. Its whole two-jet is independent of that
cubic. This permits the fourth-direction normalization before building the
three-dimensional Cauchy surface. -/
namespace Conformal49.ReferenceSliceMetric
noncomputable section
open Set Filter LongThreeMetric
open LongThreeCartesian (axis3)
open LongCubic (Tri Symmetric cubic)
open LongSurfaceCK (D dirA)
open Schlafli.DirectionalJetWords (dir)
open scoped ContDiff Topology

def x₁ : Z →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
def x₂ : Z →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D ℝ)
def x₃ : Z →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ D ℝ
def quad : Z →L[ℝ] Z →L[ℝ] ℝ := x₁.smulRight x₁ + x₂.smulRight x₂ + x₃.smulRight x₃
def base (z : Z) := 1 + (3/4:ℝ) * quad z z

theorem quad_sym (a b : Z) : quad a b = quad b a := by simp [quad,mul_comm]
private theorem baseA : AnalyticAt ℝ base 0 := by
  have a : AnalyticAt ℝ (fun z : Z => quad z z) 0 :=
    ((quad.analyticAt 0).contDiffAt.clm_apply contDiffAt_id).analyticAt
  exact analyticAt_const.add (analyticAt_const.mul a)
private theorem baseD (b : Z) : dir b base = fun x => (3/2 : ℝ)*quad b x := by
  funext x
  have h := (quad.hasFDerivAt (x:=x)).clm_apply (hasFDerivAt_id x)
  have d := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).add (h.const_mul (3/4:ℝ))
  simp only [id_eq] at d
  change fderiv ℝ (fun z => 1+(3/4:ℝ)*quad z z) x b = _
  rw [d.fderiv]
  simp [quad_sym x b]
  ring

structure ScalarJet (f : Z → ℝ) (k : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  value : f 0 = k
  first : fderiv ℝ f 0 = 0
  second : ∀ a b, dir a (dir b f) 0 = k * ((3/2 : ℝ)*quad a b)

theorem baseJet : ScalarJet base 1 := by
  refine ⟨baseA,by simp [base],?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro a
    change dir a base 0 = 0
    rw [baseD]; simp
  · intro a b
    rw [baseD]
    have d := ((quad b).hasFDerivAt (x:=0)).const_mul (3/2:ℝ)
    simp [dir,d.fderiv,quad_sym b a]

private theorem flat_product {f g : Z → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (f₀ : f 0 = 0) (df : fderiv ℝ f 0 = 0) (g₀ : g 0 = 0) : ScalarJet (f*g) 0 := by
  refine ⟨hf.mul hg,by simp [f₀],?_,fun a b => ?_⟩
  · simpa [df,f₀,g₀] using (hf.differentiableAt.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt).fderiv
  · simpa only [zero_mul] using LongThreePullback.product_flat hf hg f₀ df g₀ a b

private theorem add_flat {f g : Z → ℝ} {c : ℝ} (hf : ScalarJet f c) (hg : ScalarJet g 0) :
    ScalarJet (f+g) c := by
  refine ⟨hf.analytic.add hg.analytic,by simp [hf.value,hg.value],?_,?_⟩
  · rw [fderiv_add' hf.analytic.differentiableAt hg.analytic.differentiableAt,hf.first,hg.first,add_zero]
  · intro a b
    rw [LongThreePullback.ddadd hf.analytic hg.analytic,hf.second,hg.second,zero_mul,add_zero]

def graphScale (T : Tri Z) : Z → ℝ := base + (cubic T)*(fun z => (3/4:ℝ)*cubic T z)
def slope (T : Tri Z) (i : Fin 3) := dir (axis3 i) (cubic T)
def correction (T : Tri Z) (i j : Fin 3) := slope T i * (slope T j * graphScale T)
def field (T : Tri Z) (i j : Fin 3) : Z → ℝ :=
  if i=j then graphScale T + correction T i j else correction T i j

private theorem graphJet (T : Tri Z) (s : Symmetric T) : ScalarJet (graphScale T) 1 := by
  have a := LongCubic.analytic_cubic T (0:Z)
  have d : fderiv ℝ (cubic T) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro b
    change dir b (cubic T) 0 = 0
    rw [LongCubic.first T s]
    simp
  exact add_flat baseJet (flat_product a (analyticAt_const.mul a) (by simp [cubic]) d (by simp [cubic]))

theorem jets (T : Tri Z) (s : Symmetric T) (i j : Fin 3) :
    ScalarJet (field T i j) (if i=j then 1 else 0) := by
  have hj := graphJet T s
  have a (i : Fin 3) := dirA (LongCubic.analytic_cubic T (0:Z)) (axis3 i)
  have z (i : Fin 3) : slope T i 0 = 0 := by simp [slope,LongCubic.first T s]
  have d : fderiv ℝ (slope T i) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro b
    change dir b (dir (axis3 i) (cubic T)) 0 = 0
    rw [LongCubic.second T s]; simp
  have c : ScalarJet (correction T i j) 0 := flat_product (a i) ((a j).mul hj.analytic) (z i) d
    (by change slope T j 0 * graphScale T 0 = 0; rw [z,zero_mul])
  by_cases h : i=j
  · simpa [field,h] using add_flat hj c
  · simpa [field,h] using c

theorem field_sym (T : Tri Z) (i j : Fin 3) : field T i j = field T j i := by
  by_cases h : i=j
  · subst j; rfl
  · funext z
    simp [field,h,Ne.symm h,correction,mul_left_comm]

/-- Explicit restriction of (1 + 3 |x|² / 4) times the Euclidean metric
to the graph (z, -C(z)). -/
theorem graph_entry (T : Tri Z) (i j : Fin 3) (z : Z) :
    field T i j z = (1+(3/4 : ℝ)*(quad z z+(cubic T z)^2)) *
      ((if i=j then 1 else 0) + slope T i z * slope T j z) := by
  by_cases h : i=j <;> simp [field,h,graphScale,correction,base] <;> ring

def ambient (T : Tri Z) : Ambient where
  tangent i j := field T i.castSucc j.castSucc
  mixed i := field T i.castSucc 2
  transverse := field T 2 2

theorem normalized (T : Tri Z) (s : Symmetric T) : Normalized (ambient T) := by
  constructor
  · exact fun i j => (jets T s i.castSucc j.castSucc).analytic
  · exact fun i => (jets T s i.castSucc 2).analytic
  · exact (jets T s 2 2).analytic
  · intro i j; simpa only [Fin.castSucc_inj] using (jets T s i.castSucc j.castSucc).value
  · intro i
    have n : i.castSucc ≠ (2:Fin 3) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
    simpa only [if_neg n] using (jets T s i.castSucc 2).value
  · exact (jets T s 2 2).value.trans (if_pos rfl)
  · exact fun i j => (jets T s i.castSucc j.castSucc).first
  · exact fun i => (jets T s i.castSucc 2).first
  · exact (jets T s 2 2).first

end
end Conformal49.ReferenceSliceMetric
