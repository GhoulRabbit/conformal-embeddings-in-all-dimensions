import Conformal49.ReferenceFrame

namespace Conformal49.ReferenceFrame
noncomputable section
open LongGram
open Schlafli.RealGauss (B SymForm)
open Schlafli.FourDimSeed (frame rationalFrame squareLength)

private def u : ℝ := (Real.sqrt 3)⁻¹
private def v : ℝ := (Real.sqrt 24)⁻¹

private theorem col₀ : col frame 0 = u • basis 0 + (0:ℝ) • basis 1 := by
  funext i
  fin_cases i <;> norm_num [col,frame,Matrix.mul_diagonal,rationalFrame,squareLength,basis,Pi.single_apply,u,
    Matrix.cons_val_two,Matrix.cons_val_three]
private theorem col₁ : col frame 1 = (-2*v) • basis 0 + (3*v) • basis 1 := by
  funext i
  fin_cases i <;> norm_num [col,frame,Matrix.mul_diagonal,rationalFrame,squareLength,basis,Pi.single_apply,v,
    Matrix.cons_val_two,Matrix.cons_val_three]

private theorem plane_eval (a : Fin 5) (p q s t : ℝ) :
    bil (B a) (p • basis 0 + q • basis 1) (s • basis 0 + t • basis 1) =
      (p*s)*B a 0 0 + (p*t+q*s)*B a 0 1 + (q*t)*B a 1 1 := by
  simp [bil,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,basis,Matrix.mulVec_single_one,single_dotProduct,Schlafli.RealGauss.B_symm a 1 0]
  ring

/-- The three plane Hessians from the paper remain independent in its
ordered orthonormal frame. -/
theorem plane_rank : Function.Injective (LongThreeInitial.normals (transformed 0 0) (transformed 0 1)
    (transformed 1 1)).mulVec := by
  intro x y h
  let p := x 0-y 0
  let q := x 1-y 1
  let r := x 2-y 2
  have rel (a : Fin 5) :
      (u*u*p - 2*u*v*q + 4*v*v*r)*B a 0 0 +
        (3*u*v*q - 12*v*v*r)*B a 0 1 + (9*v*v*r)*B a 1 1 = 0 := by
    have ha := congrFun h a
    simp only [LongThreeInitial.normals,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.cons_val_fin_one,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero,transformed,normal,col₀,col₁,plane_eval] at ha
    dsimp only [p,q,r]
    simp only [show (0 : Fin 1).succ.succ = (2 : Fin 3) from rfl,
      show (0 : Fin 2).succ = (1 : Fin 3) from rfl] at ha
    linear_combination ha
  obtain ⟨p₀,q₀,r₀⟩ := Schlafli.FourDimSeed.plane_separates _ _ _ rel
  have un : u ≠ 0 := by unfold u; positivity
  have vn : v ≠ 0 := by unfold v; positivity
  have rz : r = 0 := (mul_eq_zero.mp r₀).resolve_left (by positivity)
  rw [rz] at p₀ q₀
  simp only [mul_zero,sub_zero,add_zero] at p₀ q₀
  have qz : q = 0 := (mul_eq_zero.mp q₀).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) un) vn)
  rw [qz,mul_zero,sub_zero] at p₀
  have pz : p = 0 := (mul_eq_zero.mp p₀).resolve_left (mul_ne_zero un un)
  funext i
  fin_cases i
  · exact sub_eq_zero.mp pz
  · exact sub_eq_zero.mp qz
  · exact sub_eq_zero.mp rz

abbrev Sym3 := Matrix (Fin 3) (Fin 3) ℝ
def restrict (C : SymForm) : Sym3 := fun i j => C i.castSucc j.castSucc
def frame3 := restrict frame

theorem frame3_regular : frame3.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  norm_num [frame3,restrict,frame,Matrix.mul_diagonal,rationalFrame,squareLength,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    Matrix.cons_val_two,Matrix.cons_val_three]

private theorem last_col_zero (j : Fin 3) : frame (Fin.last 3) j.castSucc = 0 :=
  Schlafli.FourDimSeed.frame_upper _ _ (Fin.castSucc_lt_last _)

private theorem restricted_congr (C : SymForm) (i j : Fin 3) :
    (frame3.transpose * restrict C * frame3) i j = (frame.transpose * C * frame) i.castSucc j.castSucc := by
  have fin4 (f : Fin 4 → ℝ) : ∑ i, f i = ∑ i : Fin 3, f i.castSucc + f (Fin.last 3) := Fin.sum_univ_castSucc f
  simp only [Matrix.mul_assoc,Matrix.mul_apply,Matrix.transpose_apply,fin4,last_col_zero,mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,frame3,restrict]

/-- The five normal columns and the scalar metric column span all six
symmetric slice entries in the exact frame used by the analytic theorem. -/
theorem slice_separates (c : Vec 5) (b : ℝ)
    (h : ∀ i j : Fin 3, c ⬝ᵥ transformed i.castSucc j.castSucc + b * (1 : Sym3) i j = 0) :
    (c,b) = (0 : Vec 5 × ℝ) := by
  have tensor : Schlafli.FourDimSeed.sliceTensor (c,b) =
      (∑ a, c a • restrict (B a)) + b • restrict Schlafli.metricLine := by
    ext i j
    simp [Schlafli.FourDimSeed.sliceTensor,Schlafli.FourDimSeed.rowValue,restrict,Matrix.sum_apply]
  apply Schlafli.FourDimSeed.flag_separates_in_basis frame3 frame3_regular (c,b)
  rw [tensor,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,restricted_congr,
    Schlafli.FourDimSeed.frame_gram,Matrix.zero_apply]
  have val (a : Fin 5) := congr_entry frame (B a) i.castSucc j.castSucc
  simp only [val]
  simpa [transformed,normal,dotProduct,Matrix.one_apply] using h i j

end
end Conformal49.ReferenceFrame
