import Schlafli.HomogeneousLift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace Schlafli.ThreeCoefficientStep
noncomputable section
open ThreeReferenceData HomogeneousLift
abbrev V := Idx → ℝ

-- Coefficients are in t=x₀+x₁+x₂, y=x₀, z=x₁. Thus the original
-- derivative ∂_{xᵢ} is ∂t + [i=0]∂y + [i=1]∂z.
def spatial (j : Idx) : V →ₗ[ℝ] V where
  toFun x i := ((Q₁ j 0*x 0+Q₁ j 1*x 1+Q₁ j 2*x 2) * (if i.val=0 then 1 else 0) +
                (Q₂ j 0*x 0+Q₂ j 1*x 1+Q₂ j 2*x 2) * (if i.val=1 then 1 else 0) +
                (Q₃ j 0*x 0+Q₃ j 1*x 1+Q₃ j 2*x 2) * (if i.val=2 then 1 else 0))/2
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def checkRows (S : Form) (i : Idx) : ℝ :=
  match i.val with
  | 0 => 2*S 0 0-S 1 1-S 2 2+2*S 1 2
  | 1 => -S 0 0+2*S 1 1-S 2 2+2*S 0 2
  | _ => -S 0 0-S 1 1+2*S 2 2+2*S 0 1
def source (H : Table Form) : Table V := fun j p q i => checkRows (H j p q) i/4

def originalD (X : Table V) (j p q : ℕ) (i l : Idx) : ℝ :=
  ((j:ℝ)+1)*X (j+1) p q l +
  (if i.val=0 then ((p:ℝ)+1)*X j (p+1) q l else 0) +
  (if i.val=1 then ((q:ℝ)+1)*X j p (q+1) l else 0)
def symDX (X : Table V) (j p q : ℕ) : Form :=
  fun i l => originalD X j p q i l + originalD X j p q l i

theorem normalized_symbol (X : Table V) (j p q : ℕ) (i : Idx) :
    checkRows (symDX X j p q) i =
    4 * applyP (spatial 0) (spatial 1) X j p q i := by
  have cases3 : ∀ m : Idx, m=0 ∨ m=1 ∨ m=2 := by decide
  rcases cases3 i with rfl|rfl|rfl <;>
    norm_num [checkRows, symDX, originalD, applyP, spatial, Q₁, Q₂, Q₃, symmetric,
      Matrix.vecCons, Fin.cons, Fin.isValue, Pi.smul_apply, smul_eq_mul] <;>
    simp (config := { decide := true }) <;> ring

private theorem rows_sub (a b : Form) (i : Idx) :
    checkRows (a-b) i = checkRows a i-checkRows b i := by
  fin_cases i <;> dsimp [checkRows,Matrix.vecCons,Fin.cons] <;> ring

theorem exact_geometric_lift (k : ℕ) (H : Table Form) (hh : Homogeneous k H)
    (hs : ∀ j p q i l, H j p q i l = H j p q l i) :
    ∃ (X : Table V) (W₁ W₂ b : Table ℝ),
      Homogeneous (k+1) X ∧ Homogeneous k W₁ ∧ Homogeneous k W₂ ∧ Homogeneous k b ∧
      ∀ j p q i l, H j p q i l = symDX X j p q i l -
        2 * W₁ j p q * (first i l : ℝ) -
        2 * W₂ j p q * (second i l : ℝ) + b j p q * (delta i l : ℝ) := by
  let X := lift (spatial 0) (spatial 1) (source H)
  have hsource : Homogeneous k (source H) := by
    intro j p q hd; funext i; simp only [source,hh j p q hd]
    fin_cases i <;> norm_num [checkRows,Matrix.vecCons,Fin.cons]
  have hx : Homogeneous (k+1) X := next_degree _ _ hsource
  let S : Table Form := fun j p q => symDX X j p q - H j p q
  have hS : Homogeneous k S := by
    intro j p q hd; dsimp [S]; rw [hh j p q hd, sub_zero]
    funext i l
    simp [symDX,originalD,hx (j+1) p q (by omega),hx j (p+1) q (by omega),
      hx j p (q+1) (by omega)]
  have hz (j p q : ℕ) (i : Idx) : checkRows (S j p q) i = 0 := by
    change checkRows (symDX X j p q-H j p q) i = 0
    rw [rows_sub,normalized_symbol]
    have h := congrFun (congrFun (congrFun (congrFun
      (exact_source (spatial 0) (spatial 1) (source H)) j) p) q) i
    change applyP (spatial 0) (spatial 1) X j p q i = checkRows (H j p q) i/4 at h
    linarith
  refine ⟨X, fun j p q => (S j p q 0 0-S j p q 2 2)/4,
    fun j p q => (S j p q 1 1-S j p q 2 2)/4, fun j p q => -(S j p q 2 2),
    hx, ?_, ?_, ?_, ?_⟩
  · intro j p q h; simp [hS j p q h]
  · intro j p q h; simp [hS j p q h]
  · intro j p q h; simp [hS j p q h]
  · intro j p q i l
    have ss (a c : Idx) : S j p q a c = S j p q c a := by
      change originalD X j p q a c + originalD X j p q c a - H j p q a c =
        originalD X j p q c a + originalD X j p q a c - H j p q c a
      rw [hs j p q a c]; ring
    have recov := reconstruct (S j p q) ss (hz j p q 0) (hz j p q 1) (hz j p q 2) i l
    have rel : S j p q i l = symDX X j p q i l-H j p q i l := rfl
    linear_combination rel - recov

#print axioms exact_geometric_lift
end
end Schlafli.ThreeCoefficientStep
