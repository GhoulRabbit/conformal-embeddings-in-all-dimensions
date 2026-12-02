import Schlafli.NewtonAlgebraEstimate
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.NewtonPointJetGauge
open NewtonAlgebraEstimate
open scoped ContDiff BigOperators
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def smoothRing (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Subring (X → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : X => (0:ℝ)))
  one_mem' := (contDiff_const : ContDiff ℝ ∞ (fun _ : X => (1:ℝ)))
  add_mem' {f g} a b := (show ContDiff ℝ ∞ f from a).add (show ContDiff ℝ ∞ g from b)
  neg_mem' {f} a := (show ContDiff ℝ ∞ f from a).neg
  mul_mem' {f g} a b := (show ContDiff ℝ ∞ f from a).mul (show ContDiff ℝ ∞ g from b)

abbrev Smooth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := ↥(smoothRing X)

def jet (k : ℕ) (x : X) (f : Smooth X) :=
  ∑ i ∈ Finset.range (k+1), ‖iteratedFDeriv ℝ i (f : X → ℝ) x‖

theorem nonneg (k : ℕ) (x : X) (f : Smooth X) : 0 ≤ jet k x f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem entry {k i : ℕ} (hi : i ≤ k) (f : Smooth X) (x : X) :
    ‖iteratedFDeriv ℝ i (f : X → ℝ) x‖ ≤ jet k x f :=
  Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j (f:X→ℝ) x‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

def constant (k : ℕ) := ∑ m ∈ Finset.range (k+1), ∑ p ∈ Finset.range (m+1), (m.choose p : ℝ)

theorem positive (k : ℕ) : 1 ≤ constant k := by
  have h := Finset.single_le_sum (f:=fun m : ℕ => ∑ p ∈ Finset.range (m+1), (m.choose p : ℝ))
    (fun _ _ => Finset.sum_nonneg (fun p _ => Nat.cast_nonneg _))
    (show 0 ∈ Finset.range (k+1) by simp)
  simpa only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,Nat.choose_self,Nat.cast_one,constant] using h

theorem product (k : ℕ) (x : X) (f g : Smooth X) :
    jet k x (f*g) ≤ constant k * (jet k x f * jet k x g) := by
  have u : ContDiff ℝ ∞ (f : X → ℝ) := f.2
  have v : ContDiff ℝ ∞ (g : X → ℝ) := g.2
  unfold jet constant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  have mk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  change ‖iteratedFDeriv ℝ m (fun y => f.val y*g.val y) x‖ ≤ _
  apply (norm_iteratedFDeriv_mul_le u v x (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞) ≤ ⊤))).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p pm
  have pk := (Nat.le_of_lt_succ (Finset.mem_range.mp pm)).trans mk
  have rk := (Nat.sub_le m p).trans mk
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (entry pk f x) (Nat.cast_nonneg _))
    (entry rk g x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (nonneg _ _ _))).trans_eq (mul_assoc _ _ _)

def gauge (k : ℕ) (x : X) : Gauge (Smooth X) := scaledGauge (jet k x) (constant k)
  (zero_le_one.trans (positive k))
  (by unfold jet; apply Finset.sum_eq_zero; intro i _; change ‖iteratedFDeriv ℝ i (fun _ : X => (0:ℝ)) x‖ = 0
      rw [iteratedFDeriv_zero_fun]; simp)
  (nonneg k x)
  (by
    intro f g
    unfold jet
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have uf : ContDiff ℝ j (f : X → ℝ) := ContDiff.of_le (n:=∞) f.2 (WithTop.coe_le_coe.mpr le_top)
    have ug : ContDiff ℝ j (g : X → ℝ) := ContDiff.of_le (n:=∞) g.2 (WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedFDeriv ℝ j (fun y => f.val y+g.val y) x‖ ≤ _
    rw [iteratedFDeriv_add_apply' uf.contDiffAt ug.contDiffAt]
    exact norm_add_le _ _)
  (product k x)

/-- The previously formalized quadratic metric remainder applies in the
actual physical C^k jet algebra, at every common point of the coordinate ball. -/
theorem physical_remainder (k : ℕ) (x : X) {s w b : Smooth X} {e f : Fin 3 → Smooth X}
    {p q h t : Row (Smooth X)} {S J M δ D : ℝ}
    (hs : (gauge k x).size s ≤ S) (hj : (gauge k x).size 1 ≤ J) (hw : (gauge k x).size w ≤ M)
    (hb : (gauge k x).size b ≤ δ) (hd : δ ≤ D)
    (he : bound (gauge k x) e J) (hf : bound (gauge k x) f J)
    (hp : rowBound (gauge k x) p M) (hq : rowBound (gauge k x) q M)
    (hh : rowBound (gauge k x) h δ) (ht : rowBound (gauge k x) t δ)
    (m : ℕ) (hm : m ≤ k) :
    ‖iteratedFDeriv ℝ m ((rem s w b e f p q h t : Smooth X) : X → ℝ) x‖ ≤
      ((J+S*M+S*D)*(2+3*S)+S*(6*J+2*(2+3*S)*M))*δ^2 := by
  apply (entry hm _ x).trans
  apply (le_mul_of_one_le_left (nonneg k x _) (positive k)).trans
  exact bounded_remainder (gauge k x) hs hj hw hb hd he hf hp hq hh ht

#print axioms physical_remainder
end
end Schlafli.NewtonPointJetGauge
