import Schlafli.QuarticWitness
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Notation

namespace Schlafli.Characteristic
open LongQuartic
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

def plusM (e f : Mono) : Mono := ⟨e.x+f.x,e.y+f.y,e.z+f.z,e.w+f.w⟩
def cubicTerms (i : Nat) : List (Mono × Int) :=
  p.filterMap fun (e,c) =>
    if exponent e i > 0 then some (predAt e i, (exponent e i : Int) * c) else none
abbrev Atom := Nat × Mono × Int
def sparse : List Atom := (exponents 9).flatMap fun r =>
  (coeffs r).map fun t => (t.1,r,t.2)
def dense : List Atom := vars.flatMap fun i =>
  (((exponents 6).take cols[i]!).zipIdx).flatMap fun (f,m) =>
    (cubicTerms i).map fun (e,c) => (starts[i]!+m,plusM e f,c)

-- Python matches all 4283 entries; the formal implications below expose this finite premise.
variable {K : Type*} [Field K] [CharZero K]
abbrev Point (K : Type*) := Fin 4 → K
def mon (x : Point K) (e : Mono) : K :=
  x 0 ^ e.x * x 1 ^ e.y * x 2 ^ e.z * x 3 ^ e.w
theorem mon_add (x : Point K) (e f : Mono) : mon x (plusM e f) = mon x e * mon x f := by
  simp [mon,plusM,pow_add]; ring
def total {A : Type*} (l : List A) (f : A → K) : K := (l.map f).sum
private theorem tmap {A B : Type*} (l : List A) (f : A → B) (g : B → K) :
    total (l.map f) g = total l (fun a => g (f a)) := by simp [total,List.map_map,Function.comp_def]
private theorem tflat {A B : Type*} (l : List A) (f : A → List B) (g : B → K) :
    total (l.flatMap f) g = total l (fun a => total (f a) g) := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simpa [total,List.map_append,List.sum_append] using congrArg (total (f a) g + ·) ih
private theorem tmul {A : Type*} (l : List A) (f : A → K) (c : K) :
    total l (fun a => c * f a) = c * total l f := List.sum_map_mul_left l f c
private theorem tcongr {A : Type*} (l : List A) (f g : A → K)
    (h : ∀ a ∈ l, f a = g a) : total l f = total l g := by
  unfold total
  rw [List.map_congr_left h]
private theorem tzero {A : Type*} (l : List A) (f : A → K)
    (h : ∀ a ∈ l, f a = 0) : total l f = 0 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h' : ∀ b ∈ l, f b = 0 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa [total,h a (by simp)] using ih h'

def formalPartial (x : Point K) (i : Nat) : K :=
  total (cubicTerms i) (fun t => (t.2 : K) * mon x t.1)

def evaluator (x : Point K) (j : Nat) (a : Atom) : K :=
  (weight a.1 j : K) * (a.2.2 : K) * mon x a.2.1
private theorem dense_vanishes (x : Point K) (j : Nat)
    (h : ∀ i ∈ vars, formalPartial x i = 0) : total dense (evaluator x j) = 0 := by
  rw [dense,tflat]
  apply tzero
  intro i hi
  rw [tflat]
  apply tzero
  intro fm _
  rcases fm with ⟨f,m⟩
  rw [tmap]
  let c : K := (weight (starts[i]!+m) j : K) * mon x f
  calc
    _ = total (cubicTerms i) (fun t => c * ((t.2 : K) * mon x t.1)) := by
      apply tcongr; rintro ⟨e,b⟩ _; dsimp [evaluator,c]; rw [mon_add]; ring
    _ = c * formalPartial x i := tmul _ _ _
    _ = 0 := by rw [h i hi,mul_zero]

private theorem fold_spec (l : List (Nat × Int)) (j : Nat) (a : Int) :
    l.foldl (fun s vc => s+vc.2*weight vc.1 j) a =
      a + (l.map fun vc => vc.2*weight vc.1 j).sum := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih => simp [List.foldl_cons,ih,add_assoc]
private theorem sparse_row (l : List (Nat × Int)) (x : Point K) (r : Mono) (j : Nat) :
    total (l.map fun t => (t.1,r,t.2)) (evaluator x j) =
      (coefficient l j : K) * mon x r := by
  rw [tmap, coefficient, fold_spec]
  simp only [zero_add,Int.cast_list_sum]
  unfold total evaluator
  rw [← List.sum_map_mul_right]
  simp [List.map_map,Function.comp_def,mul_comm]

private theorem filter_total {A : Type*} (l : List A) (t : A → Bool) (f : A → K) :
    total l (fun a => if t a then f a else 0) = total (l.filter t) f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    cases ha : t a <;> simp_all [total,List.filter_cons]

def unit9 (j : Fin 4) : Mono :=
  ⟨if j=0 then 9 else 0,if j=1 then 9 else 0,if j=2 then 9 else 0,if j=3 then 9 else 0⟩
private theorem picked (j : Fin 4) :
    (exponents 9).filter (fun e => exponent e j == 9) = [unit9 j] := by fin_cases j <;> decide
private theorem mono9 (x : Point K) (j : Fin 4) : mon x (unit9 j) = x j ^ 9 := by
  fin_cases j <;> simp [mon,unit9]

theorem characteristic_certificate (reordered : sparse.Perm dense) (x : Point K) (j : Fin 4) :
    total dense (evaluator x j) = (denom : K) * (x j)^9 := by
  have hj : j.val ∈ vars := by fin_cases j <;> decide
  calc
    _ = total sparse (evaluator x j) := ((reordered.symm).map _).sum_eq
    _ = total (exponents 9) (fun r => (coefficient (coeffs r) j : K)*mon x r) := by
      rw [sparse,tflat]; apply tcongr; intro r _; exact sparse_row _ _ _ _
    _ = total (exponents 9) (fun r => if exponent r j == 9 then (denom : K)*mon x r else 0) := by
      apply tcongr; intro r hr
      have h₁ := List.all_eq_true.mp verified_identity_coefficients r hr
      unfold verifies at h₁
      have h₂ := List.all_eq_true.mp h₁ j.val hj
      have hc : coefficient (coeffs r) j = (if exponent r j == 9 then denom else 0) :=
        eq_of_beq h₂
      rw [hc]; split <;> simp_all
    _ = _ := by rw [filter_total, picked]; simp [total,mono9]

/-- Over every field of characteristic zero the four formal partials of the
coefficient polynomial checked by LongQuartic have no common nonzero zero. -/
theorem common_zero (reordered : sparse.Perm dense) (x : Point K) (h : ∀ i ∈ vars, formalPartial x i = 0) : x = 0 := by
  funext i
  have z := (characteristic_certificate reordered x i).symm.trans (dense_vanishes x i h)
  have hn : (denom : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt denominator_positive)
  exact pow_eq_zero (mul_eq_zero.mp z |>.resolve_left hn)

#print axioms common_zero

def coordLine (x : Point ℝ) (i : Fin 4) (t : ℝ) : Point ℝ :=
  match i.val with
  | 0 => ![t,x 1,x 2,x 3]
  | 1 => ![x 0,t,x 2,x 3]
  | 2 => ![x 0,x 1,t,x 3]
  | _ => ![x 0,x 1,x 2,t]

private theorem mon_d (x : Point ℝ) (i : Fin 4) (e : Mono) :
    HasDerivAt (fun t => mon (coordLine x i t) e)
      ((exponent e i : ℝ) * mon x (predAt e i)) (x i) := by
  fin_cases i
  · simpa [mon,coordLine,exponent,predAt,mul_assoc] using
      ((((hasDerivAt_pow e.x (x 0)).mul_const (x 1^e.y)).mul_const (x 2^e.z)).mul_const (x 3^e.w))
  · convert ((((hasDerivAt_pow e.y (x 1)).const_mul (x 0^e.x)).mul_const (x 2^e.z)).mul_const (x 3^e.w)) using 1 <;>
       simp [mon,coordLine,exponent,predAt] <;> ring
  · convert (((hasDerivAt_pow e.z (x 2)).const_mul (x 0^e.x*x 1^e.y)).mul_const (x 3^e.w)) using 1 <;>
       simp [mon,coordLine,exponent,predAt] <;> ring
  · convert ((hasDerivAt_pow e.w (x 3)).const_mul (x 0^e.x*x 1^e.y*x 2^e.z)) using 1 <;>
       simp [mon,coordLine,exponent,predAt] <;> ring

noncomputable def quarticValue (x : Point ℝ) : ℝ := total p (fun ec => (ec.2 : ℝ) * mon x ec.1)

private theorem list_deriv (x : Point ℝ) (i : Fin 4) (l : List (Mono × Int)) :
    HasDerivAt (fun t => total l (fun ec => (ec.2 : ℝ) * mon (coordLine x i t) ec.1))
      (total (l.filterMap fun (e,c) =>
        if exponent e i > 0 then some (predAt e i, (exponent e i : Int) * c) else none)
        (fun ec => (ec.2 : ℝ) * mon x ec.1)) (x i) := by
  induction l with
  | nil => simpa [total] using (hasDerivAt_const (x i) (0:ℝ))
  | cons hd l ih =>
    rcases hd with ⟨e,c⟩
    have a := HasDerivAt.add (HasDerivAt.const_mul (c : ℝ) (mon_d x i e)) ih
    by_cases hp : exponent e i > 0
    · convert a using 1 <;> simp [total,hp,List.filterMap_cons] <;> ring
    · have he : exponent e i = 0 := Nat.eq_zero_of_not_pos hp
      simpa [total,hp,he,List.filterMap_cons] using a

theorem coordinate_derivative (x : Point ℝ) (i : Fin 4) :
    deriv (fun t => quarticValue (coordLine x i t)) (x i) = formalPartial x i :=
  (list_deriv x i p).deriv


theorem nonzero_gradient (reordered : sparse.Perm dense) (x : Point ℝ) (hx : x ≠ 0) :
    ∃ i : Fin 4, deriv (fun t => quarticValue (coordLine x i t)) (x i) ≠ 0 := by
  by_contra! h
  apply hx
  apply common_zero reordered
  intro i hi
  have hi' : i < 4 := by simp [vars] at hi; omega
  simpa only [coordinate_derivative] using h ⟨i,hi'⟩

#print axioms nonzero_gradient
end Schlafli.Characteristic
