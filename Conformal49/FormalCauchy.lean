import Conformal49.AnalyticTimeStep

/-! Formal solution in the time variable of the four-dimensional normal equations.
The scalar unknown is b with h=b g.  Each equation is polynomial in this
coordinate.  Spatial derivatives act on its coefficient functions, not on
independent pointwise jet variables.  This file makes no convergence assertion. -/
namespace Conformal49.FormalCauchy
noncomputable section
open Schlafli.FourDimAnalyticSlice (part)
open CKNormalForm (I A Y time spatial)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

abbrev X := Fin 3 → ℝ
abbrev Series := ℕ → X → ℝ
abbrev Fields := Fin 10 → X → ℝ
abbrev History := ℕ → Fields
abbrev MetricSeries := I → I → Series

def dTime (a : Series) (n : ℕ) (x : X) := (n+1 : ℕ) * a (n+1) x
def product (a b : Series) (n : ℕ) (x : X) : ℝ :=
  ∑ j : Fin (n+1), a j.val x * b (n-j.val) x

/-- k bounds the number of time derivatives taken on any unknown field. -/
inductive Expr : ℕ → Type where
  | unknown (c : Fin 10) : Expr 0
  | given (s : Series) : Expr 0
  | lift {k} (e : Expr k) : Expr (k+1)
  | space {k} (a : A) (e : Expr k) : Expr k
  | tm {k} (e : Expr k) : Expr (k+1)
  | plus {k} (e f : Expr k) : Expr k
  | minus {k} (e f : Expr k) : Expr k
  | times {k} (e f : Expr k) : Expr k
  | scale {k} (r : ℝ) (e : Expr k) : Expr k
  | total {k} (e : Y → Expr k) : Expr k

def eval {k : ℕ} (e : Expr k) (U : History) : Series :=
  match e with
  | .unknown c => fun n => U n c
  | .given s => s
  | .lift f => eval f U
  | .space a f => fun n => part a (eval f U n)
  | .tm f => dTime (eval f U)
  | .plus f g => fun n x => eval f U n x + eval g U n x
  | .minus f g => fun n x => eval f U n x - eval g U n x
  | .times f g => product (eval f U) (eval g U)
  | .scale r f => fun n x => r * eval f U n x
  | .total f => fun n x => ∑ i, eval (f i) U n x

def Agree (U V : History) (n : ℕ) : Prop := ∀ j ≤ n, U j = V j

theorem Agree.mono {U V : History} {a b : ℕ} (h : Agree U V b) (hab : a ≤ b) :
    Agree U V a := fun j hj => h j (hj.trans hab)

theorem eval_congr {k : ℕ} (e : Expr k) (n : ℕ) {U V : History}
    (h : Agree U V (n+k)) : eval e U n = eval e V n := by
  induction e generalizing n with
  | unknown c => exact congrFun (h n (by omega)) c
  | given s => rfl
  | lift e ih => exact ih n (h.mono (by omega))
  | space a e ih =>
    change part a (eval e U n) = part a (eval e V n)
    rw [ih n h]
  | tm f ih =>
    funext x
    change (n+1 : ℕ) * eval f U (n+1) x = _
    rw [ih (n+1) (h.mono (by omega))]
    rfl
  | plus f g ih jh =>
    funext x
    simp only [eval,ih n h,jh n h]
  | minus f g ih jh =>
    funext x
    simp only [eval,ih n h,jh n h]
  | times f g ih jh =>
    funext x
    change product _ _ n x = product _ _ n x
    unfold product
    apply Finset.sum_congr rfl
    intro j _
    rw [ih j.val (h.mono (by have := j.isLt; omega)), jh (n-j.val) (h.mono (by omega))]
  | scale r f ih =>
    funext x
    simp only [eval,ih n h]
  | total f ih =>
    funext x
    simp only [eval]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (ih j n h) x

def anyDeriv (i : I) (e : Expr 0) : Expr 1 :=
  if hi : i.val < 3 then .lift (.space ⟨i.val,hi⟩ e) else .tm e

def field (i : Y) : Expr 0 := .unknown i.castSucc
def factor : Expr 0 := .unknown 9
def hj (g : MetricSeries) (i j : I) : Expr 0 := .times factor (.given (g i j))

/-- Coefficient matrix of the pure time accelerations (F_tt,b_tt).
The scalar column on the six spatial rows is g_ab/2. -/
def rowExpr (g : MetricSeries) (r c : Fin 10) : Expr 1 :=
  if hr : r.val < 4 then
    if hc : c.val < 9 then anyDeriv ⟨r.val,hr⟩ (field ⟨c.val,hc⟩) else .lift (.given 0)
  else
    let ab := Schlafli.FourDimSeed.slots ⟨r.val-4, by omega⟩
    if hc : c.val < 9 then .lift (.space ab.1 (.space ab.2 (field ⟨c.val,hc⟩)))
    else .lift (.scale (1/2) (.given (g (spatial ab.1) (spatial ab.2))))

/-- The two kinds of right hand sides, after extracting b_tt g_ab/2.
All differentiated unknowns occurring here use at most one time derivative. -/
def rhsExpr (g : MetricSeries) (r : Fin 10) : Expr 1 :=
  if hr : r.val < 4 then
    let i : I := ⟨r.val,hr⟩
    .minus (.tm (hj g time i)) (.scale (1/2) (anyDeriv i (hj g time time)))
  else
    let ab := Schlafli.FourDimSeed.slots ⟨r.val-4, by omega⟩
    let i := spatial ab.1
    let j := spatial ab.2
    let crossed := Expr.plus (.space ab.1 (.tm (hj g j time))) (.space ab.2 (.tm (hj g i time)))
    let prescribed := Expr.plus (.lift (.times factor (.given (dTime (dTime (g i j))))))
      (.scale 2 (.times (.tm factor) (.lift (.given (dTime (g i j))))))
    .plus (.total (fun l => .times (.space ab.1 (.tm (field l))) (.space ab.2 (.tm (field l)))))
      (.scale (1/2) (.minus (.minus crossed prescribed) (.lift (.space ab.1 (.space ab.2 (hj g time time))))))

def mat (g : MetricSeries) (U : History) (n : ℕ) (x : X) :
    Matrix (Fin 10) (Fin 10) ℝ := fun i j => eval (rowExpr g i j) U n x

def right (g : MetricSeries) (U : History) (n : ℕ) (x : X) : Fin 10 → ℝ :=
  fun i => eval (rhsExpr g i) U n x

theorem mat_congr (g : MetricSeries) (n : ℕ) (x : X) {U V : History}
    (h : Agree U V (n+1)) : mat g U n x = mat g V n x := by
  ext i j
  exact congrFun (eval_congr (rowExpr g i j) n h) x

theorem right_congr (g : MetricSeries) (n : ℕ) (x : X) {U V : History}
    (h : Agree U V (n+1)) : right g U n x = right g V n x := by
  funext i
  exact congrFun (eval_congr (rhsExpr g i) n h) x

def weight (n : ℕ) : ℝ := ((n:ℝ)+1)*((n:ℝ)+2)
theorem weight_ne (n : ℕ) : weight n ≠ 0 := by unfold weight; positivity
def accel (U : History) (n : ℕ) (x : X) : Fin 10 → ℝ := fun i => weight n * U (n+2) i x

/-- Positive-order matrix coefficients in the convolution M(t) U_tt(t). -/
def tail (g : MetricSeries) (U : History) (n : ℕ) (x : X) : Fin 10 → ℝ :=
  ∑ j : Fin n, (mat g U (j.val+1) x).mulVec (accel U (n-1-j.val) x)

theorem tail_congr (g : MetricSeries) (n : ℕ) (x : X) {U V : History}
    (h : Agree U V (n+1)) : tail g U n x = tail g V n x := by
  unfold tail
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have hm := mat_congr g (j.val+1) x (h.mono (by omega))
  have ha : accel U (n-1-j.val) x = accel V (n-1-j.val) x := by
    funext i
    simp only [accel, h (n-1-j.val+2) (by omega)]
  rw [hm,ha]

def advance (g : MetricSeries) (n : ℕ) (U : History) : Fields := fun i x =>
  (weight n)⁻¹ * CKNormalForm.cramerSolve (mat g U 0 x) (right g U n x-tail g U n x) i

theorem advance_congr (g : MetricSeries) (n : ℕ) {U V : History}
    (h : Agree U V (n+1)) : advance g n U = advance g n V := by
  funext i x
  unfold advance
  rw [mat_congr g 0 x (h.mono (by omega)),right_congr g n x h,tail_congr g n x h]

def coeffs (g : MetricSeries) (u v : Fields) : (n : ℕ) → Fields
  | 0 => u
  | 1 => v
  | n+2 => advance g n (fun j => if _hj : j < n+2 then coeffs g u v j else 0)
termination_by n => n

theorem coeffs_next (g : MetricSeries) (u v : Fields) (n : ℕ) :
    coeffs g u v (n+2) = advance g n (coeffs g u v) := by
  rw [coeffs.eq_3]
  apply advance_congr
  intro j hj
  simp [show j < n+2 by omega]

def initial (u v : Fields) : History
  | 0 => u
  | 1 => v
  | _+2 => 0

theorem same_initial (g : MetricSeries) (u v : Fields) :
    Agree (coeffs g u v) (initial u v) 1 := by
  intro j hj
  interval_cases j <;> simp [coeffs,initial]

private theorem cramer_equation {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (b c : Fin m → ℝ) (det : M.det ≠ 0) :
    M.mulVec (CKNormalForm.cramerSolve M (b-c)) + c = b := by
  rw [CKNormalForm.cramerSolve,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,
    inv_mul_cancel₀ det,one_smul, sub_add_cancel]

private theorem accel_of_advance (g : MetricSeries) (n : ℕ) (U : History)
    (step : U (n+2) = advance g n U) (x : X) :
    accel U n x = CKNormalForm.cramerSolve (mat g U 0 x) (right g U n x-tail g U n x) := by
  funext i
  unfold accel
  rw [step]
  exact mul_inv_cancel_left₀ (weight_ne n) _

private theorem step_equations (g : MetricSeries) (n : ℕ) (U : History) (x : X)
    (det : (mat g U 0 x).det ≠ 0) (step : U (n+2) = advance g n U) :
    (mat g U 0 x).mulVec (accel U n x) + tail g U n x = right g U n x := by
  rw [accel_of_advance g n U step x]
  exact cramer_equation _ _ _ det

/-- Every time coefficient of the ten nonlinear Cauchy equations is satisfied;
the only pointwise hypothesis on the recurrence is the initial determinant. -/
theorem all_orders (g : MetricSeries) (u v : Fields) (x : X)
    (hd : (mat g (initial u v) 0 x).det ≠ 0) (n : ℕ) :
    let U := coeffs g u v
    (mat g U 0 x).mulVec (accel U n x) + tail g U n x = right g U n x := by
  apply step_equations
  · intro hzero
    exact hd ((congrArg Matrix.det (mat_congr g 0 x (same_initial g u v))).symm.trans hzero)
  · exact coeffs_next g u v n

end
end Conformal49.FormalCauchy
