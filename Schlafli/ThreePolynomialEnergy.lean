import Schlafli.ThreeSymbol
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A polynomial symmetrizer for three by three first order systems, evaluated
on the actual three-dimensional conformal reference pencil. -/
namespace Schlafli.ThreePolynomialEnergy

abbrev Point := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def pairing (p q x y z a b c : ℝ) : ℝ :=
  p^2*x*a + 3*q*(x*b+y*a) - p*(x*c+z*a) + 2*p*y*b + 3*z*c

theorem companion (p q x y z a b c : ℝ) :
    pairing p q y z (p*y+q*x) a b c =
    pairing p q x y z b c (p*b+q*a) := by unfold pairing; ring

theorem squares (p q x y z : ℝ) :
    6*p*pairing p q x y z x y z - (4*p^3-27*q^2)*x^2 =
    2*p*(3*z-p*x)^2 + 3*(2*p*y+3*q*x)^2 := by unfold pairing; ring

def act (M : Mat) (x : Point) : Point := fun i =>
  M i 0 * x 0 + M i 1 * x 1 + M i 2 * x 2

def component (M : Mat) (p q : ℝ) (x y : Point) (i : Fin 3) : ℝ :=
  pairing p q (x i) (act M x i) (act M (act M x) i)
              (y i) (act M y i) (act M (act M y) i)

def energy (M : Mat) (p q : ℝ) (x y : Point) : ℝ :=
  component M p q x y 0 + component M p q x y 1 + component M p q x y 2

def squareNorm (x : Point) : ℝ := (x 0)^2 + (x 1)^2 + (x 2)^2

theorem symmetric (M : Mat) (p q : ℝ) (x y : Point) :
    energy M p q x y = energy M p q y x := by unfold energy component pairing; ring

theorem symmetrizes (M : Mat) (p q : ℝ)
    (h : ∀ x i, act M (act M (act M x)) i = p * act M x i + q*x i)
    (x y : Point) : energy M p q (act M x) y = energy M p q x (act M y) := by
  have hc (i : Fin 3) : component M p q (act M x) y i = component M p q x (act M y) i := by
    unfold component
    rw [h x i, h y i]
    exact companion _ _ _ _ _ _ _ _
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hc 0) (hc 1)) (hc 2)

theorem lower (M : Mat) (p q : ℝ) (hp : 0 ≤ p) (x : Point) :
    (4*p^3-27*q^2)*squareNorm x ≤ 6*p*energy M p q x x := by
  have hc (i : Fin 3) : 0 ≤ 6*p*component M p q x x i - (4*p^3-27*q^2)*(x i)^2 := by
    unfold component
    rw [squares]
    positivity
  unfold squareNorm energy
  linarith only [hc 0, hc 1, hc 2]

open ThreeSymbol
noncomputable def reference (u v : ℝ) : Mat := fun i j => -(pencil u v (-u-v) i j)/2
noncomputable def refP (u v : ℝ) := 7 * lengthSq u v / 8
noncomputable def refQ (u v : ℝ) := 10 * product u v / 8

private noncomputable def entry (u v : ℝ) (i j : Fin 3) : ℝ :=
  -(match i.val, j.val with
    | 0,0 => 2*u | 0,1 => (-u-v)-v | 0,_ => v-(-u-v)
    | 1,0 => (-u-v)-u | 1,1 => 2*v | 1,_ => u-(-u-v)
    | _,0 => v-u | _,1 => u-v | _,_ => 2*(-u-v))/2

private theorem reference_entry (u v : ℝ) (i j : Fin 3) : reference u v i j = entry u v i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem actual_recurrence (u v : ℝ) (x : Point) (i : Fin 3) :
    act (reference u v) (act (reference u v) (act (reference u v) x)) i =
    refP u v * act (reference u v) x i + refQ u v * x i := by
  have indices : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases indices i with rfl|rfl|rfl <;> simp only [act, reference_entry] <;> norm_num [entry, refP, refQ, lengthSq, product] <;> ring

theorem actual_symmetrizes (u v : ℝ) (x y : Point) :
    energy (reference u v) (refP u v) (refQ u v) (act (reference u v) x) y =
    energy (reference u v) (refP u v) (refQ u v) x (act (reference u v) y) :=
  symmetrizes _ _ _ (actual_recurrence u v) x y

theorem actual_unit_coercivity (u v : ℝ) (hu : lengthSq u v = 1) (x : Point) :
    (81/224 : ℝ) * squareNorm x ≤ energy (reference u v) (refP u v) (refQ u v) x x := by
  have hp : refP u v = 7/8 := by rw [refP, hu]; norm_num
  have D : 243/128 ≤ 4*(refP u v)^3-27*(refQ u v)^2 := by
    have bound := product_bound u v
    rw [hu] at bound
    rw [hp, refQ]
    nlinarith only [bound]
  have hx : 0 ≤ squareNorm x := by unfold squareNorm; positivity
  have extended := mul_le_mul_of_nonneg_right D hx
  have L := lower (reference u v) (refP u v) (refQ u v) (by rw [hp]; norm_num) x
  rw [hp] at L ⊢
  rw [hp] at extended
  linarith only [L, extended]

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem energy_contDiff {n : WithTop ℕ∞} (M : E → Mat) (p q : E → ℝ)
    (hM : ∀ i j, ContDiff ℝ n (fun z => M z i j))
    (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) (x y : Point) :
    ContDiff ℝ n (fun z => energy (M z) (p z) (q z) x y) := by
  have hact (v : Point) (i : Fin 3) : ContDiff ℝ n (fun z => act (M z) v i) := by
    unfold act
    exact (((hM i 0).mul contDiff_const).add ((hM i 1).mul contDiff_const)).add ((hM i 2).mul contDiff_const)
  have hact2 (v : Point) (i : Fin 3) : ContDiff ℝ n (fun z => act (M z) (act (M z) v) i) := by
    change ContDiff ℝ n (fun z => M z i 0 * act (M z) v 0 + M z i 1 * act (M z) v 1 + M z i 2 * act (M z) v 2)
    exact (((hM i 0).mul (hact v 0)).add ((hM i 1).mul (hact v 1))).add ((hM i 2).mul (hact v 2))
  have hcomp (i : Fin 3) : ContDiff ℝ n (fun z => component (M z) (p z) (q z) x y i) := by
    unfold component pairing
    repeat' first | exact hact2 _ _ | exact hact _ _ | exact hp | exact hq | exact contDiff_const | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.neg | apply ContDiff.mul | apply ContDiff.pow
  unfold energy
  exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)

#print axioms actual_symmetrizes
#print axioms actual_unit_coercivity
#print axioms energy_contDiff
end Schlafli.ThreePolynomialEnergy
