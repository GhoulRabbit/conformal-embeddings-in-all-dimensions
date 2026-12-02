import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Schlafli.ThreeReferenceData

abbrev Idx := Fin 3
abbrev ZForm := Matrix Idx Idx ℤ
abbrev Form := Matrix Idx Idx ℝ
def symmetric {K : Type*} (a b c d e f : K) (i j : Idx) : K :=
  match i.val,j.val with
  | 0,0 => a | 0,1 => b | 0,_ => c
  | 1,0 => b | 1,1 => d | 1,_ => e
  | _,0 => c | _,1 => e | _,_ => f
def first : ZForm := symmetric 2 1 1 0 (-2) 0
def second : ZForm := symmetric 0 1 (-2) 2 1 0
def delta : ZForm := symmetric 1 0 0 1 0 1
def schouten : ZForm := !![-1,4,-3;4,-1,-3;-3,-3,-4]
def tensor (i j k l : Idx) : ℤ :=
   first i k * first j l - first i l * first j k +
   second i k * second j l - second i l * second j k
def conformalTensor (i j k l : Idx) : ℤ :=
  delta i k * schouten j l + delta j l * schouten i k -
  delta i l * schouten j k - delta j k * schouten i l

theorem gauss_certificate : ∀ i j k l, tensor i j k l = conformalTensor i j k l := by decide
theorem real_gauss (i j k l : Idx) :
    (first i k : ℝ)*first j l - (first i l : ℝ)*first j k +
    (second i k : ℝ)*second j l - (second i l : ℝ)*second j k =
    (delta i k : ℝ)*schouten j l + (delta j l : ℝ)*schouten i k -
    (delta i l : ℝ)*schouten j k - (delta j k : ℝ)*schouten i l := by
  exact_mod_cast gauss_certificate i j k l

def atPair (m : ZForm) (v w : Idx → ℤ) : ℤ :=
  ∑ i, ∑ j, v i * m i j * w j
def tangentU : Idx → ℤ := ![1,1,-2]
def tangentV : Idx → ℤ := ![1,-1,0]
def restricted (m : ZForm) : List ℤ :=
  [atPair m tangentU tangentU, atPair m tangentU tangentV, atPair m tangentV tangentV]
theorem flag_tables :
    restricted first = [8,-4,0] ∧ restricted second = [8,4,0] ∧
    restricted delta = [6,0,2] := by decide
theorem flag_independent (a b c : ℝ) (h₁ : 8*a + 8*b + 6*c = 0)
    (h₂ : -4*a + 4*b = 0) (h₃ : 2*c = 0) : a=0 ∧ b=0 ∧ c=0 := by
  exact ⟨by linarith,by linarith,by linarith⟩

def Q₁ : Form := symmetric 2 0 0 (-1) 1 (-1)
def Q₂ : Form := symmetric (-1) 0 1 2 0 (-1)
def Q₃ : Form := symmetric (-1) 1 0 (-1) 0 2

/-- The Frobenius pairing with the three symmetric coordinate rows. Summing
    upper entries twice counts exactly both terms of each off-diagonal pair. -/
def pairing (x : Form) (m : ZForm) : ℝ :=
  x 0 0 * (m 0 0 : ℝ) + x 1 1 * (m 1 1 : ℝ) + x 2 2 * (m 2 2 : ℝ) +
  2 * (x 0 1 * (m 0 1 : ℝ) + x 0 2 * (m 0 2 : ℝ) + x 1 2 * (m 1 2 : ℝ))
theorem spans_actual_kernel (x : Form) (hsymm : ∀ i j, x i j = x j i)
    (h₁ : pairing x first = 0) (h₂ : pairing x second = 0)
    (h₃ : pairing x delta = 0) (i j : Idx) :
    x i j = x 1 2 * Q₁ i j + x 0 2 * Q₂ i j + x 0 1 * Q₃ i j := by
  norm_num [pairing,first,second,delta,symmetric] at h₁ h₂ h₃
  have e₁ := hsymm 1 0
  have e₂ := hsymm 2 0
  have e₃ := hsymm 2 1
  have cases3 : ∀ k : Idx, k=0 ∨ k=1 ∨ k=2 := by decide
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    norm_num [Q₁,Q₂,Q₃,symmetric] <;> linarith

theorem generators_annihilate :
    ∀ q ∈ [Q₁,Q₂,Q₃], pairing q first = 0 ∧ pairing q second = 0 ∧ pairing q delta = 0 := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl <;> norm_num [pairing,first,second,delta,Q₁,Q₂,Q₃,symmetric]

#print axioms real_gauss
#print axioms flag_tables
#print axioms flag_independent
#print axioms spans_actual_kernel
#print axioms generators_annihilate
end Schlafli.ThreeReferenceData
