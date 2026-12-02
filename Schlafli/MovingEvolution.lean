import Schlafli.ThreeMovingPencil
import Schlafli.ThreeSmoothChart

namespace Schlafli.MovingEvolution
open Matrix ThreeMovingPencil ThreeMovingGeometry ThreePolynomialEnergy
noncomputable section

abbrev P := Fin 3 → ℝ
abbrev J3 := Matrix (Fin 3) (Fin 3) ℝ

def mix (z : Jet) := remaining z * safeInv (pivot z)
def diag3 (J : J3) : P := fun i => J i i
def off3 (J : J3) : P := fun i => J (leftIndex i) (rightIndex i) + J (rightIndex i) (leftIndex i)
def normalOff (H : J3) : P := fun i => H (leftIndex i) (rightIndex i)
def stack (x y : P) : Six → ℝ := Sum.elim x y
def principal (z : Jet) (J : J3) : P :=
  off3 J - (2:ℝ) • (mix z *ᵥ stack 0 (diag3 J))
/-- H is the prescribed metric variation divided by 2(1+sw). -/
def force (z : Jet) (X : P) (H : J3) : P :=
  (2:ℝ) • (normalOff H + mix z *ᵥ stack X (-(diag3 H)))
def inputs (X : P) (J H : J3) := stack X (diag3 J - diag3 H)
def recover (z : Jet) (X : P) (J H : J3) : Six → ℝ :=
  safeInv (pivot z) *ᵥ inputs X J H
def outer (ξ u : P) : J3 := fun i j => ξ i * u j

private theorem stack_add (x y v w : P) :
    stack (x+v) (y+w) = stack x y + stack v w := by
  funext i; cases i <;> rfl

theorem inhomogeneous (z : Jet) (X : P) (J H : J3) :
    principal z J = force z X H ↔
    mix z *ᵥ inputs X J H = (1/2:ℝ) • off3 J - normalOff H := by
  have split : inputs X J H = stack X (-diag3 H) + stack 0 (diag3 J) := by
    rw [← stack_add]; simp [inputs, sub_eq_add_neg, add_comm]
  rw [split, Matrix.mulVec_add]
  constructor <;> intro h <;> ext i
  all_goals
    have hh := congrFun h i
    simp [principal,force,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
    linarith only [hh]

theorem principal_add (z : Jet) (J K : J3) :
    principal z (J+K) = principal z J + principal z K := by
  have hd : stack 0 (diag3 (J+K)) = stack 0 (diag3 J) + stack 0 (diag3 K) := by
    rw [← stack_add]; simp; rfl
  unfold principal
  rw [hd,Matrix.mulVec_add]
  ext i; simp [off3]; ring

theorem principal_outer (z : Jet) (ξ u : P) :
    principal z (outer ξ u) = raw z ξ *ᵥ u := by
  ext i
  rw [residual_symbol]
  have ho : off3 (outer ξ u) i = (offTwice ξ *ᵥ u) i := by
    fin_cases i <;> simp [off3,outer,leftIndex,rightIndex,offTwice,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  change off3 (outer ξ u) i - 2 * _ = _
  rw [ho]; rfl

def firstCov : P := ![1,0,-1]
def secondCov : P := ![0,1,-1]
/-- The three physical derivatives after t=x1+x2+x3, y1=x1-x3, y2=x2-x3. -/
def physicalJet (dt dy₁ dy₂ : P) : J3 :=
  outer (fun _ => 1) dt + outer firstCov dy₁ + outer secondCov dy₂

theorem physical_symbol (z : Jet) (dt dy₁ dy₂ : P) :
    principal z (physicalJet dt dy₁ dy₂) =
      time z *ᵥ dt + raw z firstCov *ᵥ dy₁ + raw z secondCov *ᵥ dy₂ := by
  simp only [physicalJet,principal_add,principal_outer,time]

/-- Includes all zero-order terms in X and all six prescribed metric components. -/
theorem all_rows_of_evolution (z : Jet) (X dt dy₁ dy₂ : P) (H : J3)
    (hp : 2 < (pivot z).det) (ht : 4 < (time z).det)
    (ev : dt = normalized z (1,0) *ᵥ dy₁ + normalized z (0,1) *ᵥ dy₂ +
      safeInv (time z) *ᵥ force z X H) :
    let J := physicalJet dt dy₁ dy₂
    let b := recover z X J H
    pivot z *ᵥ b = inputs X J H ∧
      remaining z *ᵥ b = (1/2:ℝ) • off3 J - normalOff H := by
  have it : time z * safeInv (time z) = 1 := by
    rw [safe_eq _ (by linarith)]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by linarith))
  have ip : pivot z * safeInv (pivot z) = 1 := by
    rw [safe_eq _ (by linarith)]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by linarith))
  have norm1 : normalized z (1,0) = -(safeInv (time z) * raw z firstCov) := by
    unfold normalized firstCov; norm_num
  have norm2 : normalized z (0,1) = -(safeInv (time z) * raw z secondCov) := by
    unfold normalized secondCov; norm_num
  have ep : principal z (physicalJet dt dy₁ dy₂) = force z X H := by
    rw [physical_symbol, ev, norm1, norm2]
    simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, it, Matrix.one_mul,Matrix.one_mulVec]
    abel
  constructor
  · change pivot z *ᵥ (safeInv (pivot z) *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, ip, Matrix.one_mulVec]
  · change remaining z *ᵥ (safeInv (pivot z) *ᵥ _) = _
    rw [Matrix.mulVec_mulVec]
    exact (inhomogeneous _ _ _ _).mp ep

#print axioms all_rows_of_evolution
end
end Schlafli.MovingEvolution
