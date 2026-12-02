import Schlafli.MovingEvolution
import Schlafli.ThreeNewtonRemainder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Schlafli.MovingMetricIdentity
open ParameterVariation ThreeMovingPencil ThreeNewtonRemainder
open Matrix
noncomputable section
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def basis (i : I) : T := (1 : Mat) i
def d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : T → E) (i : I) (x : T) : E :=
  fderiv ℝ F x (basis i)
def Xcomp (s : ℝ) (u : T → T) (v : T → N) (A : T → T) (B : T → N) (j : I) (x : T) :=
  dot (basis j) (A x) + s*dot (d u j x) (A x) + dot (d v j x) (B x)
def curv (s : ℝ) (u : T → T) (v : T → N) (A : T → T) (B : T → N) (i j : I) (x : T) :=
  s*dot (d (d u j) i x) (A x) + dot (d (d v j) i x) (B x)
def tang (s : ℝ) (u : T → T) (v : T → N) (A : T → T) (B : T → N) (i j : I) (x : T) :=
  dot (basis j) (d A i x) + s*dot (d u j x) (d A i x) + dot (d v j x) (d B i x)

private theorem compF {n : ℕ} {F : T → Fin n → ℝ} {x : T} (hF : DifferentiableAt ℝ F x)
    (k : Fin n) : HasFDerivAt (fun y => F y k) ((ContinuousLinearMap.proj (R:=ℝ) k).comp (fderiv ℝ F x)) x := (hasFDerivAt_apply (𝕜:=ℝ) k (F x)).comp x hF.hasFDerivAt
private theorem dotF {n : ℕ} {F G : T → Fin n → ℝ} {x : T}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (fun y => dot (F y) (G y)) x ∧
    ∀ i, d (fun y => dot (F y) (G y)) i x =
      dot (d F i x) (G x) + dot (F x) (d G i x) := by
  have h := HasFDerivAt.sum (u:=Finset.univ) (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
    (compF hF k).mul (compF hG k))
  refine ⟨h.differentiableAt,fun i => ?_⟩
  unfold d
  rw [show fderiv ℝ (fun y => dot (F y) (G y)) x = _ from h.fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul,dot,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem dF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : T → E} {x : T}
    (hF : ContDiffAt ℝ 2 F x) (j : I) :
    DifferentiableAt ℝ (d F j) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by decide)
  exact (h.differentiableAt (by decide)).clm_apply (differentiableAt_const _)

theorem d_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : T → E} {x : T}
    (hF : ContDiffAt ℝ 2 F x) (i j : I) : d (d F j) i x = d (d F i) j x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by decide)
  have h' := h.differentiableAt (by decide : (1:WithTop ℕ∞) ≤ 1)
  unfold d
  rw [fderiv_clm_apply h' (differentiableAt_const (basis j)),fderiv_clm_apply h' (differentiableAt_const (basis i))]
  simpa using (hF.isSymmSndFDerivAt (by simp)) (basis i) (basis j)

theorem derivative_X {s : ℝ} {u A : T → T} {v B : T → N} {x : T}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (i j : I) :
    d (Xcomp s u v A B j) i x = curv s u v A B i j x + tang s u v A B i j x := by
  have hc := dotF (differentiableAt_const (c:=basis j)) hA
  have h1 := dotF (dF hu j) hA
  have h2 := dotF (dF hv j) hB
  change (fderiv ℝ (fun y => dot (basis j) (A y) + s*dot (d u j y) (A y) + dot (d v j y) (B y)) x) (basis i) = _
  rw [fderiv_add (hc.1.add (h1.1.const_mul s)) h2.1, fderiv_add hc.1 (h1.1.const_mul s),
    fderiv_const_mul h1.1]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change d _ i x + s * d _ i x + d _ i x = _
  rw [hc.2,h1.2,h2.2]
  simp [curv,tang,d,dot,Finset.sum_add_distrib]
  ring

def actualJet (s : ℝ) (u : T → T) (v : T → N) (x : T) : Jet :=
  (s, ![fun i => d u i x, fun i => ![d v i x 0,d v i x 1,0]],
    ![fun i j => d (d u j) i x, fun i j => ![d (d v j) i x 0,d (d v j) i x 1,d (d v j) i x 1]])

def pack (A : T) (B : N) (β : ℝ) : Six → ℝ := Sum.elim A ![B 0,B 1,β]

private theorem basis_left (j : I) (t : T) : dot (basis j) t = t j := by
  classical simp [dot,basis,Matrix.one_apply]
private theorem dot_swap {n : ℕ} (a b : Fin n → ℝ) : dot a b = dot b a := by
  simp only [dot,mul_comm]
private theorem basis_right (t : T) (j : I) : dot t (basis j) = t j := by
  rw [dot_swap,basis_left]
theorem met_eq (s : ℝ) (u : T → T) (v : T → N) (x : T) (i j : I) :
    met (actualJet s u v x) i j =
      dot (basis i) (basis j) + s*finite s (basis i) (basis j) (d u i x) (d u j x) (d v i x) (d v j x) := by
  simp only [finite,basis_left,basis_right,met,actualJet,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,Matrix.head_cons,Matrix.cons_val_succ]
  unfold basis
  simp only [Matrix.one_apply]
  simp only [dot,Fin.sum_univ_two,Fin.sum_univ_three]
  ring

theorem pivot_tangent (s : ℝ) (u A : T → T) (v B : T → N) (x : T) (β : ℝ) (j : I) :
    (pivot (actualJet s u v x) *ᵥ pack (A x) (B x) β) (.inl j) = Xcomp s u v A B j x := by
  fin_cases j <;> simp [pivot,actualJet,tangentRight,pack,mulVec,dotProduct,Fintype.sum_sum_type,
    Xcomp,Fin.sum_univ_three,Fin.sum_univ_two,dot,basis,Matrix.one_apply,add_mul] <;> ring

theorem pivot_diagonal (s : ℝ) (u A : T → T) (v B : T → N) (x : T) (β : ℝ) (j : I) :
    (pivot (actualJet s u v x) *ᵥ pack (A x) (B x) β) (.inr j) =
    curv s u v A B j j x + met (actualJet s u v x) j j * β := by
  simp [pivot,normalRow,pack,actualJet,mulVec,dotProduct,Fintype.sum_sum_type,
    curv,dot,Fin.sum_univ_three,Fin.sum_univ_two]
  ring

theorem remaining_off (s : ℝ) (u A : T → T) (v B : T → N) (x : T) (β : ℝ) (k : I) :
    (remaining (actualJet s u v x) *ᵥ pack (A x) (B x) β) k =
    curv s u v A B (leftIndex k) (rightIndex k) x +
    met (actualJet s u v x) (leftIndex k) (rightIndex k) * β := by
  simp [remaining,normalRow,pack,actualJet,mulVec,dotProduct,Fintype.sum_sum_type,
    curv,dot,Fin.sum_univ_three,Fin.sum_univ_two]
  ring

def jac (X : T → T) (x : T) : Mat := fun i j => d (fun y => X y j) i x

theorem recovered_entry {s : ℝ} {u A : T → T} {v B : T → N} {x : T}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (X : T → T) (w β : T → ℝ) (i j : I) (H : ℝ)
    (hX : ∀ k, (fun y => X y k) =ᶠ[nhds x] Xcomp s u v A B k)
    (hrow : curv s u v A B i j x + met (actualJet s u v x) i j * β x =
      (jac X x i j + jac X x j i)/2-H) :
    HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s (fun y => u y+t • A y)
      (fun y => v y+t • B y) (fun y => w y+t*(-2*(1+s*w y)*β y)) x (basis i) (basis j))
      (2*(1+s*w x)*H) 0 := by
  have hJ (k l : I) : jac X x k l = curv s u v A B k l x + tang s u v A B k l x := by
    calc
      _ = d (Xcomp s u v A B l) k x := congrArg (fun L : T →L[ℝ] ℝ => L (basis k)) ((hX l).fderiv_eq (𝕜:=ℝ))
      _ = _ := derivative_X hu hv hA hB _ _
  have hs : curv s u v A B j i x = curv s u v A B i j x := by
    unfold curv
    rw [d_comm hu j i,d_comm hv j i]
  rw [hJ,hJ,hs] at hrow
  have hh : (-2*β x)*met (actualJet s u v x) i j + tang s u v A B i j x + tang s u v A B j i x = 2*H := by
    linarith
  have hfirst : first s (basis i) (basis j) (rows u v x (basis i)) (rows u v x (basis j))
      (rows A B x (basis i)) (rows A B x (basis j)) = tang s u v A B i j x + tang s u v A B j i x := by
    simp only [first,quad,tang,rows,d]
    rw [dot_swap (fderiv ℝ A x (basis i)) (basis j),dot_swap (fderiv ℝ B x (basis i)) (fderiv ℝ v x (basis j)),
      dot_swap (fderiv ℝ A x (basis i)) (fderiv ℝ u x (basis j))]
    ring
  convert actual_variation (hu.differentiableAt (by decide)) hA (hv.differentiableAt (by decide)) hB
    s w (fun y => -2*(1+s*w y)*β y) (basis i) (basis j) using 1
  unfold linearized
  rw [hfirst]
  change 2*(1+s*w x)*H = _*(dot _ _ + s*finite _ _ _ (d u i x) (d u j x) (d v i x) (d v j x)) + _
  rw [← met_eq]
  linear_combination -(1+s*w x)*hh

/-- The Cauchy solve returns six packed scalar functions. These two row
    equations are exactly the outputs of all_rows_of_evolution, in a neighbourhood
    of the point. H is the requested variation divided by twice the factor. -/
theorem six_entries {s : ℝ} {u A : T → T} {v B : T → N} {x : T}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (X : T → T) (w β : T → ℝ) (H : T → Mat)
    (hp : ∀ᶠ y in nhds x, pivot (actualJet s u v y) *ᵥ pack (A y) (B y) (β y) =
      MovingEvolution.inputs (X y) (jac X y) (H y))
    (hr : remaining (actualJet s u v x) *ᵥ pack (A x) (B x) (β x) =
      (1/2:ℝ) • MovingEvolution.off3 (jac X x) - MovingEvolution.normalOff (H x)) :
    ∀ i j : I, i ≤ j → HasDerivAt (fun t : ℝ =>
      ThreeParameterMap.reducedMap s (fun y => u y+t • A y) (fun y => v y+t • B y)
        (fun y => w y+t*(-2*(1+s*w y)*β y)) x (basis i) (basis j))
      (2*(1+s*w x)*H x i j) 0 := by
  have hx (k : I) : (fun y => X y k) =ᶠ[nhds x] Xcomp s u v A B k := by
    filter_upwards [hp] with y hy
    simpa only [pivot_tangent,MovingEvolution.inputs,MovingEvolution.stack,Sum.elim_inl] using
      (congrFun hy (.inl k)).symm
  have hd (k : I) : curv s u v A B k k x + met (actualJet s u v x) k k * β x =
      (jac X x k k + jac X x k k)/2-H x k k := by
    have h := congrFun hp.self_of_nhds (.inr k)
    simpa only [pivot_diagonal,MovingEvolution.inputs,MovingEvolution.stack,MovingEvolution.diag3,
      Sum.elim_inr,Pi.sub_apply,add_self_div_two] using h
  have ho (k : I) : curv s u v A B (leftIndex k) (rightIndex k) x +
      met (actualJet s u v x) (leftIndex k) (rightIndex k)*β x =
      (jac X x (leftIndex k) (rightIndex k) + jac X x (rightIndex k) (leftIndex k))/2 -
        H x (leftIndex k) (rightIndex k) := by
    have h := congrFun hr k
    simpa only [remaining_off,MovingEvolution.off3,MovingEvolution.normalOff,Pi.smul_apply,smul_eq_mul,
      Pi.sub_apply,div_eq_inv_mul,mul_one] using h
  intro i j hij
  apply recovered_entry hu hv hA hB X w β i j _ hx
  have cases3 : ∀ i j : I, i ≤ j → i=j ∨ ∃ k, i=leftIndex k ∧ j=rightIndex k := by decide
  rcases cases3 i j hij with rfl | ⟨k,rfl,rfl⟩
  · exact hd _
  · exact ho _

#print axioms d_comm
#print axioms derivative_X
#print axioms six_entries

end
end Schlafli.MovingMetricIdentity



