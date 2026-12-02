import Schlafli.SeeleyInterval

namespace Schlafli.SeeleyParameters
open SeeleyExtension SeeleyInterval SeeleyMoments Set
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]

theorem continuousHalf (f : X → ℝ → E) (t : X → ℝ)
    (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) (ht : Continuous t)
    {A : ℝ} (b : ∀ x y, ‖f x y‖ ≤ A) :
    Continuous (fun x => extend (f x) (t x)) := by
  have r : Continuous (fun x => reflected (f x) 0 (t x)) := by
    apply continuous_tsum _ ((absolute_moments 0).mul_right A)
      (fun n x => row_norm _ _ _ _ (fun _ _ => b _ _))
    intro n; apply continuous_finset_sum; intro j _
    exact (hf.comp (continuous_id.prodMk (continuous_const.mul ht))).const_smul _
  apply Continuous.if _ (hf.comp (continuous_id.prodMk ht)) r
  intro x hx
  have z : t x = 0 := frontier_Ici_subset 0 (ht.frontier_preimage_subset (Ici 0) hx)
  change f x (t x) = reflected (f x) 0 (t x)
  rw [z,seam]

theorem boundedHalf (f : ℝ → E) (A : ℝ) (b : ∀ y, ‖f y‖ ≤ A) (x : ℝ) :
    ‖extend f x‖ ≤ max A (∑' n, B 0 n*A) := by
  by_cases hx : 0 ≤ x
  · rw [extend,if_pos hx]; exact (b x).trans (le_max_left _ _)
  · rw [extend,if_neg hx,reflected]
    have s := (absolute_moments 0).mul_right A
    have bd (n : ℕ) := row_norm f 0 n x (fun _ _ => b _)
    have h := Summable.of_nonneg_of_le (fun n => norm_nonneg (row f 0 n x)) bd s
    exact (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum bd s).trans (le_max_right _ _))

theorem cutoffNorm (x : ℝ) : ‖left x‖ ≤ 1 ∧ ‖right x‖ ≤ 1 := by
  have a := Real.smoothTransition.nonneg (x+1)
  have u := Real.smoothTransition.le_one (x+1)
  have b := Real.smoothTransition.nonneg (2-3*x)
  have v := Real.smoothTransition.le_one (2-3*x)
  have c := Real.smoothTransition.nonneg (2-3*(1-x))
  have w := Real.smoothTransition.le_one (2-3*(1-x))
  unfold left right front
  constructor
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a b)]; nlinarith [mul_nonneg a (sub_nonneg.mpr v)]
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a (sub_nonneg.mpr w))]; nlinarith [mul_nonneg a c]

theorem continuousInterval (f : X → ℝ → E) (t : X → ℝ)
    (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) (ht : Continuous t)
    {A : ℝ} (b : ∀ x y, ‖f x y‖ ≤ A) :
    Continuous (fun x => interval (f x) (t x)) := by
  have bd (w : ℝ) (v : E) (h : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ A) : ‖w • v‖ ≤ A :=
    (norm_smul_le w v).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans hv)
  exact (continuousHalf (fun x y => left y • f x y) t
    ((leftSmooth.continuous.comp continuous_snd).smul hf) ht
    (fun x y => bd _ _ (cutoffNorm y).1 (b _ _))).add
    (continuousHalf (fun x y => right y • f x (1-y)) (fun x => 1-t x)
    ((rightSmooth.continuous.comp continuous_snd).smul
      (hf.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))))
    (continuous_const.sub ht) (fun x y => bd _ _ (cutoffNorm y).2 (b _ _)))

def upper (A : ℝ) := 2*max A (∑' n, B 0 n*A)

theorem boundedInterval (f : ℝ → E) (A : ℝ) (b : ∀ y, ‖f y‖ ≤ A) (x : ℝ) :
    ‖interval f x‖ ≤ upper A := by
  have a := boundedHalf (fun y => left y • f y) A (fun y => (norm_smul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (cutoffNorm y).1).trans (b _))) x
  have c := boundedHalf (fun y => right y • f (1-y)) A (fun y => (norm_smul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (cutoffNorm y).2).trans (b _))) (1-x)
  exact (norm_add_le _ _).trans (by unfold upper; linarith)

#print axioms continuousInterval
#print axioms boundedInterval
end
end Schlafli.SeeleyParameters
