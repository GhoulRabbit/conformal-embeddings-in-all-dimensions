import Schlafli.NewtonGuardedComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.NewtonSourceProducts
open Set
open scoped ContDiff BigOperators
noncomputable section
variable {X N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Set X} {T h : N → ℝ} {k : ℕ}

/-- The amplitude h is fixed across all derivatives through the chosen order.
This is used for the *actual source term* in the geometric correction. -/
structure Bounds (T h : N → ℝ) (D : Set X) (k : ℕ) (f : N → X → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) D
  estimate : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x∈D →
    ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C*T i^j*h i

theorem Bounds.mul {f g : N → X → ℝ} (op : IsOpen D) (ht : ∀ i,0≤T i) (hh : ∀ i,0≤h i)
    (a : Bounds T (fun _ => 1) D k f) (b : Bounds T h D k g) :
    Bounds T h D k (fun i x => f i x*g i x) := by
  refine ⟨fun i => (a.smooth i).mul (b.smooth i),?_⟩
  intro j hj
  choose A hA boundA using a.estimate
  choose B hB boundB using b.estimate
  let W (p : ℕ) := if l : p ≤ j then (j.choose p : ℝ)*A p (l.trans hj)*B (j-p) ((Nat.sub_le _ _).trans hj) else 0
  have hW (p : ℕ) (hp : p ∈ Finset.range (j+1)) : 0 ≤ W p := by
    dsimp [W]; rw [dif_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hp))]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA _ _)) (hB _ _)
  refine ⟨∑ p ∈ Finset.range (j+1), W p,Finset.sum_nonneg hW,fun i x hx => ?_⟩
  have le := norm_iteratedFDerivWithin_mul_le (a.smooth i) (b.smooth i) op.uniqueDiffOn hx (n:=j) (WithTop.coe_le_coe.mpr le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ op hx] at le
  apply le.trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have pj := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  have pa := boundA p (pj.trans hj) i x hx
  simp only [mul_one] at pa
  have pb := boundB (j-p) ((Nat.sub_le _ _).trans hj) i x hx
  have positive : 0 ≤ (j.choose p : ℝ)*(A p (pj.trans hj)*T i^p) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA _ _) (pow_nonneg (ht i) _))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left pa (Nat.cast_nonneg _)) pb (norm_nonneg _) positive).trans_eq
  dsimp [W]; rw [dif_pos pj]
  have powers : T i^p*T i^(j-p)=T i^j := by rw [← pow_add,Nat.add_sub_of_le pj]
  calc
    _ = (j.choose p : ℝ)*A p (pj.trans hj)*B (j-p) ((Nat.sub_le _ _).trans hj)*
        (T i^p*T i^(j-p))*h i := by ring
    _ = _ := by rw [powers]

theorem Bounds.add {f g : N → X → ℝ} (op : IsOpen D) (a : Bounds T h D k f) (b : Bounds T h D k g) :
    Bounds T h D k (fun i x => f i x+g i x) := by
  refine ⟨fun i => (a.smooth i).add (b.smooth i),fun j hj => ?_⟩
  obtain ⟨A,hA,ha⟩ := a.estimate j hj
  obtain ⟨B,hB,hb⟩ := b.estimate j hj
  refine ⟨A+B,add_nonneg hA hB,fun i x hx => ?_⟩
  have u := ((a.smooth i).contDiffAt (op.mem_nhds hx)).of_le (m:=(j:WithTop ℕ∞)) (WithTop.coe_le_coe.mpr le_top)
  have v := ((b.smooth i).contDiffAt (op.mem_nhds hx)).of_le (m:=(j:WithTop ℕ∞)) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDeriv_add_apply' u v]
  exact (norm_add_le _ _).trans ((add_le_add (ha i x hx) (hb i x hx)).trans_eq (by ring))

#print axioms Bounds.mul
end
end Schlafli.NewtonSourceProducts
