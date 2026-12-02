import Schlafli.SeeleyParameters

namespace Schlafli.SeeleyParameters
open SeeleyExtension SeeleyInterval SeeleyMoments
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem dHalf (f g : ℝ → ℝ → E) (d : ∀ s y, HasDerivAt (fun t => f t y) (g s y) s)
    {A D : ℝ} (b : ∀ s y, ‖f s y‖ ≤ A) (bd : ∀ s y, ‖g s y‖ ≤ D) (s x : ℝ) :
    HasDerivAt (fun t => extend (f t) x) (extend (g s) x) s := by
  by_cases hx : 0 ≤ x
  · simpa only [extend,if_pos hx] using d s x
  · simp only [extend,if_neg hx,reflected]
    have ds (n : ℕ) (t : ℝ) : HasDerivAt (fun u => row (f u) 0 n x) (row (g t) 0 n x) t := by
      exact HasDerivAt.sum (fun j _ => (d t (-freq n j*x)).const_smul (weight n j 0))
    exact hasDerivAt_tsum (y₀:=(0:ℝ)) ((absolute_moments 0).mul_right D) ds
      (fun n t => row_norm _ _ _ _ (fun _ _ => bd _ _))
      (((absolute_moments 0).mul_right A).of_norm_bounded _ (fun n => row_norm _ _ _ _ (fun _ _ => b _ _))) s

/-- A spatial derivative may be passed through the time/normal-direction
extension, for bounded families and bounded first spatial derivative. -/
theorem parameterDerivative (f g : ℝ → ℝ → E) (d : ∀ s y, HasDerivAt (fun t => f t y) (g s y) s)
    {A D : ℝ} (b : ∀ s y, ‖f s y‖ ≤ A) (bd : ∀ s y, ‖g s y‖ ≤ D) (s x : ℝ) :
    HasDerivAt (fun t => interval (f t) x) (interval (g s) x) s := by
  have K {v : E} {w M : ℝ} (hw : ‖w‖ ≤ 1) (h : ‖v‖ ≤ M) : ‖w • v‖ ≤ M :=
    (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans h)
  exact (dHalf (fun t y => left y • f t y) (fun t y => left y • g t y)
    (fun t y => (d t y).const_smul _) (fun t y => K (cutoffNorm y).1 (b _ _))
    (fun t y => K (cutoffNorm y).1 (bd _ _)) s x).add
    (dHalf (fun t y => right y • f t (1-y)) (fun t y => right y • g t (1-y))
    (fun t y => (d t (1-y)).const_smul _) (fun t y => K (cutoffNorm y).2 (b _ _))
    (fun t y => K (cutoffNorm y).2 (bd _ _)) s (1-x))

#print axioms parameterDerivative

/-- Every transverse derivative of the single extension is exactly the
extension of that transverse derivative. The bound is allowed to depend
on its order. -/
theorem pureTransverse (f : ℕ → ℝ → ℝ → E)
    (d : ∀ j s y, HasDerivAt (fun t => f j t y) (f (j+1) s y) s)
    (A : ℕ → ℝ) (b : ∀ j s y, ‖f j s y‖ ≤ A j) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => interval (f 0 t) x) = fun t => interval (f k t) x := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]; funext t
    exact (parameterDerivative _ _ (d k) (b k) (b (k+1)) t x).deriv

#print axioms pureTransverse
end
end Schlafli.SeeleyParameters
