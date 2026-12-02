import Schlafli.ConcreteNewtonStageTails

namespace Schlafli.NewtonResidualInterpolation
open NewtonTorusSmoothing NewtonFourierTail ConcreteNewtonStage
noncomputable section

/-- The two Fourier cutoffs have disjoint support, so even in arbitrary
Sobolev order no triangle-inequality or unbounded projection is assumed. -/
theorem split (f : Field) (T : ℝ) (j : ℕ)
    (left : Summable (mass j (coeff (smooth T f)))) (right : Summable (mass j (coeff (f-smooth T f)))) :
    normAt j f ≤ normAt j (smooth T f) + normAt j (f-smooth T f) := by
  have cell (k : Mode) : mass j (coeff f) k =
      mass j (coeff (smooth T f)) k + mass j (coeff (f-smooth T f)) k := by
    rw [coeff_smooth,coeff_tail]
    by_cases h : weight k ≤ T <;> simp [mass,low,h]
  have sum := (left.hasSum.add right.hasSum).congr_fun cell
  have eq := sum.tsum_eq
  have sl : 0 ≤ ∑' k, mass j (coeff (smooth T f)) k := tsum_nonneg fun _ => sq_nonneg _
  have sr : 0 ≤ ∑' k, mass j (coeff (f-smooth T f)) k := tsum_nonneg fun _ => sq_nonneg _
  unfold normAt sob
  rw [eq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt sl, Real.sq_sqrt sr,
      mul_nonneg (Real.sqrt_nonneg (∑' k, mass j (coeff (smooth T f)) k))
        (Real.sqrt_nonneg (∑' k, mass j (coeff (f-smooth T f)) k))]

/-- Uniform control of every finite derivative loss by the measured low residual
plus a rapidly falling term: the preceding iterate is band-limited at T^(2/3).
The same physical field occurs on both sides. -/
theorem intermediate {I : Type*} (θ prev : I → ℝ) (E : I → Field) (b q loss : ℕ)
    (ht : ∀ i, 1 ≤ θ i) (hx : ∀ i, 0 ≤ prev i) (adj : ∀ i, (θ i)^2=(prev i)^3)
    (reg : ∀ i j, Summable (mass j (coeff (E i))))
    (high : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, normAt (b+q+l) (E i) ≤ C*(prev i)^(l+loss)) :
    ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ i,
      normAt (b+q) (E i) ≤ (θ i)^q * normAt b (E i) + K/(θ i)^m := by
  intro m
  let l := 3*m+2*loss
  obtain ⟨K,hK,upper⟩ := high l
  refine ⟨K,hK,fun i => ?_⟩
  have lo := low_gain (θ i) (zero_le_one.trans (ht i)) b q (coeff (E i)) (reg i b)
  have hi := high_decay (θ i) (lt_of_lt_of_le zero_lt_one (ht i)) (b+q) l (coeff (E i)) (reg i _)
  have L : Summable (mass (b+q) (coeff (smooth (θ i) (E i)))) := by rw [coeff_smooth]; exact lo.1
  have R : Summable (mass (b+q) (coeff (E i - smooth (θ i) (E i)))) := by rw [coeff_tail]; exact hi.1
  apply (split (E i) (θ i) (b+q) L R).trans
  apply add_le_add
  · unfold normAt; rw [coeff_smooth]; exact lo.2
  · exact single_tail (hx i) (ht i) (adj i) _ loss l m le_rfl (E i) hK (reg i _) (upper i)

#print axioms intermediate
end
end Schlafli.NewtonResidualInterpolation
