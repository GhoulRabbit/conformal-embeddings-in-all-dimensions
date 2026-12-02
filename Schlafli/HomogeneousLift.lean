import Schlafli.ThreeReferenceData
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

namespace Schlafli.HomogeneousLift

/-! Ordinary monomial coefficients in (time, y₁, y₂). The two spatial
matrices need not commute. The initial-time polynomial is chosen zero. -/
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Table (V : Type*) := ℕ → ℕ → ℕ → V

noncomputable def lift (A B : V →ₗ[ℝ] V) (f : Table V) : Table V
  | 0, _, _ => 0
  | j+1, p, q => ((j:ℝ)+1)⁻¹ • (f j p q -
      ((p:ℝ)+1) • A (lift A B f j (p+1) q) -
      ((q:ℝ)+1) • B (lift A B f j p (q+1)))

/-- Coefficient of the normalized differential operator ∂t + A∂₁ + B∂₂. -/
def applyP (A B : V →ₗ[ℝ] V) (c : Table V) (j p q : ℕ) : V :=
  ((j:ℝ)+1) • c (j+1) p q + ((p:ℝ)+1) • A (c j (p+1) q) +
    ((q:ℝ)+1) • B (c j p (q+1))

theorem exact_source (A B : V →ₗ[ℝ] V) (f : Table V) :
    applyP A B (lift A B f) = f := by
  funext j p q
  have nz : (j:ℝ) + 1 ≠ 0 := by positivity
  simp only [applyP, lift, smul_smul, mul_inv_cancel₀ nz, one_smul]
  abel

def Homogeneous (k : ℕ) (f : Table V) : Prop :=
  ∀ j p q, j+p+q ≠ k → f j p q = 0

/-- Each homogeneous polynomial lifts to a finite polynomial of exactly
the next homogeneous degree (the zero polynomial is allowed). -/
theorem next_degree (A B : V →ₗ[ℝ] V) {k : ℕ} {f : Table V}
    (h : Homogeneous k f) : Homogeneous (k+1) (lift A B f) := by
  intro j
  induction j with
  | zero => intro p q _; rfl
  | succ j ih =>
    intro p q hdeg
    rw [lift, h j p q (by omega), ih (p+1) q (by omega), ih p (q+1) (by omega)]
    simp

open ThreeReferenceData

/-- After the three compatibility equations, all six symmetric entries can
be filled with the actual two normal forms and the scalar conformal variable. -/
theorem reconstruct (s : Form) (hs : ∀ i j, s i j = s j i)
    (h₁ : 2*s 0 0 - s 1 1 - s 2 2 + 2*s 1 2 = 0)
    (h₂ : -s 0 0 + 2*s 1 1 - s 2 2 + 2*s 0 2 = 0)
    (h₃ : -s 0 0 - s 1 1 + 2*s 2 2 + 2*s 0 1 = 0) (i j : Idx) :
    s i j = 2*((s 0 0-s 2 2)/4)*(first i j : ℝ) +
            2*((s 1 1-s 2 2)/4)*(second i j : ℝ) + s 2 2*(delta i j : ℝ) := by
  have h₁₀ := hs 1 0
  have h₂₀ := hs 2 0
  have h₂₁ := hs 2 1
  have three : ∀ l : Idx, l=0 ∨ l=1 ∨ l=2 := by decide
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    norm_num [first,second,delta,symmetric] <;> linarith

#print axioms exact_source
#print axioms next_degree
#print axioms reconstruct
end Schlafli.HomogeneousLift
