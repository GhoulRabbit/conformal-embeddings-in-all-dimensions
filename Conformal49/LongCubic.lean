import Schlafli.DirectionalJetWords
import Schlafli.FourDimAnalyticSlice

/-! The actual cubic coordinate change in Long's prescribed-jet argument.
Its first and second derivatives vanish at zero and its third derivative
is the prescribed symmetric array, including repeated indices. -/
namespace Conformal49.LongCubic
noncomputable section
open Schlafli.DirectionalJetWords
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Tri (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ

def cubic (T : Tri E) (x : E) := T x x x / 6

theorem analytic_cubic (T : Tri E) (x : E) : AnalyticAt ℝ (cubic T) x := by
  have h := (ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E) (F:=E →L[ℝ] E →L[ℝ] ℝ)
    (n:=ω) T).contDiffAt (x:=x)
  exact (((h.clm_apply contDiffAt_id).clm_apply contDiffAt_id).div_const 6).analyticAt

private theorem tri_rate (T : Tri E) (a x : E) :
    dir a (fun y => T y y y) x = T a x x + T x a x + T x x a := by
  have hT : HasFDerivAt (fun y : E => T y) T x :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=E) (F:=E →L[ℝ] E →L[ℝ] ℝ) T
  let M := (T x).comp (ContinuousLinearMap.id ℝ E) + T.flip x
  have h2 : HasFDerivAt (fun y : E => T y y) M x := hT.clm_apply (hasFDerivAt_id x)
  have h3 : HasFDerivAt (fun y : E => T y y y)
      ((T x x).comp (ContinuousLinearMap.id ℝ E) + M.flip x) x := h2.clm_apply (hasFDerivAt_id x)
  simp [dir,h3.fderiv,M,add_comm,add_left_comm,add_assoc]

private theorem scale_rate (k : ℝ) {f : E → ℝ} {x : E} (a : E)
    (hf : DifferentiableAt ℝ f x) :
    dir a (fun y => f y / k) x = dir a f x / k := by
  rw [show (fun y => f y / k) = (fun y => f y * k⁻¹) by funext y; rw [div_eq_mul_inv]]
  simp [dir,(hf.hasFDerivAt.mul_const k⁻¹).fderiv,div_eq_mul_inv,mul_comm]

structure Symmetric (T : Tri E) : Prop where
  first : ∀ a b c, T a b c = T b a c
  last : ∀ a b c, T a b c = T a c b

theorem first (T : Tri E) (sym : Symmetric T) (a : E) :
    dir a (cubic T) = fun x => T a x x / 2 := by
  funext x
  have hT := ContinuousLinearMap.differentiableAt (𝕜:=ℝ) (E:=E)
    (F:=E →L[ℝ] E →L[ℝ] ℝ) T (x:=x)
  have d : DifferentiableAt ℝ (fun y => T y y y) x :=
    (hT.clm_apply differentiableAt_id).clm_apply differentiableAt_id
  change dir a (fun y => T y y y / 6) x = _
  rw [scale_rate 6 a d]
  rw [tri_rate T a x, sym.last x x a, sym.first x a x]
  ring

theorem second (T : Tri E) (sym : Symmetric T) (a b : E) :
    dir b (dir a (cubic T)) = fun x => T a b x := by
  rw [first T sym]
  funext x
  have h2 : HasFDerivAt (fun y : E => T a y) (T a) x := (T a).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E => T a y y)
      ((T a x).comp (ContinuousLinearMap.id ℝ E) + (T a).flip x) x := h2.clm_apply (hasFDerivAt_id x)
  have d : DifferentiableAt ℝ (fun y => T a y y) x :=
    (T a).differentiableAt.clm_apply differentiableAt_id
  rw [scale_rate 2 b d]
  simp [dir,h3.fderiv,sym.last a x b]

theorem third (T : Tri E) (sym : Symmetric T) (a b c x : E) :
    dir c (dir b (dir a (cubic T))) x = T a b c := by
  rw [second T sym]
  exact congrArg (fun p : E →L[ℝ] ℝ => p c) (T a b).fderiv

variable {d : ℕ}
abbrev X (d : ℕ) := Fin d → ℝ
def axis (i : Fin d) : X d := Pi.single i 1
private abbrev proj (i : Fin d) : X d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => ℝ) i

def tensor (t : Fin d → Fin d → Fin d → ℝ) : Tri (X d) :=
  ∑ i, ∑ j, ∑ k, t i j k • (proj i).smulRight ((proj j).smulRight (proj k))

theorem expand (t : Fin d → Fin d → Fin d → ℝ) (a b c : X d) :
    tensor t a b c = ∑ i, ∑ j, ∑ k, t i j k * (a i * (b j * c k)) := by
  simp [tensor,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

theorem on_axes (t : Fin d → Fin d → Fin d → ℝ) (i j k : Fin d) :
    tensor t (axis i) (axis j) (axis k) = t i j k := by
  simp [expand,axis,Pi.single_apply,mul_ite,ite_mul]

theorem symmetric_tensor (t : Fin d → Fin d → Fin d → ℝ)
    (h₁ : ∀ i j k, t i j k = t j i k) (h₂ : ∀ i j k, t i j k = t i k j) :
    Symmetric (tensor t) := by
  constructor
  · intro a b c
    rw [expand,expand,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [h₁ j i k]
    ring
  · intro a b c
    rw [expand,expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [h₂ i k j]
    ring

/-- True derivatives of the scalar used to shear the last coordinate. -/
theorem realize (t : Fin d → Fin d → Fin d → ℝ)
    (h₁ : ∀ i j k, t i j k = t j i k) (h₂ : ∀ i j k, t i j k = t i k j) :
    ∃ C : X d → ℝ, (∀ x, AnalyticAt ℝ C x) ∧ C 0 = 0 ∧
      (∀ a, dir a C 0 = 0) ∧ (∀ a b, dir b (dir a C) 0 = 0) ∧
      ∀ i j k, dir (axis k) (dir (axis j) (dir (axis i) C)) 0 = t i j k := by
  have s := symmetric_tensor t h₁ h₂
  refine ⟨cubic (tensor t), analytic_cubic _, by simp [cubic], ?_, ?_, ?_⟩
  · intro a; rw [first _ s]; simp
  · intro a b; rw [second _ s]; simp
  · intro i j k; rw [third _ s,on_axes]

end
end Conformal49.LongCubic
