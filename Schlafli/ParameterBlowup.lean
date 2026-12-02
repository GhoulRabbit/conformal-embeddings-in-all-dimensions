import Schlafli.ThreePolynomialSeed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Real.Sqrt

namespace Schlafli.ParameterBlowup
open ThreeReferenceData ThreePolynomialSeed
noncomputable section

/-- Input consists of the two source directions, their tangential correction
    derivatives, and the two normal derivatives in each direction. -/
def reduced (s w : ℝ) (v z u h : Vec) (a b c d : ℝ) : ℝ :=
  w*dot v z + (1+s*w)*(dot u z+dot v h+a*c+b*d+s*dot u h)

/-- The true (weighted) bilinear Gram at the derivative rows of
    (id+sU, sqrt(s)V). No division occurs in its reduced family. -/
theorem gram_exact {s : ℝ} (hs : 0 ≤ s) (w : ℝ) (v z u h : Vec) (a b c d : ℝ) :
    (1+s*w) * (dot (fun i => v i+s*u i) (fun i => z i+s*h i) +
      (Real.sqrt s*a)*(Real.sqrt s*c) + (Real.sqrt s*b)*(Real.sqrt s*d)) =
    dot v z+s*reduced s w v z u h a b c d := by
  have e := Real.sq_sqrt hs
  unfold reduced dot
  linear_combination ((1+s*w)*(a*c+b*d)) * e

theorem tangent_path {f g : ℝ → ℝ} {p d s : ℝ} (hf : HasDerivAt f p 0)
    (hg : HasDerivAt g d 0) :
    deriv (fun t => f t+s*g t) 0 = p+s*d := (hf.add (hg.const_mul s)).deriv
theorem normal_path {f : ℝ → ℝ} {d s : ℝ} (hf : HasDerivAt f d 0) :
    deriv (fun t => Real.sqrt s*f t) 0 = Real.sqrt s*d := (hf.const_mul _).deriv

theorem reduced_smooth (w : ℝ) (v z u h : Vec) (a b c d : ℝ)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun s => reduced s w v z u h a b c d) := by
  exact contDiff_const.add ((contDiff_const.add (contDiff_id.mul contDiff_const)).mul
    (contDiff_const.add (contDiff_id.mul contDiff_const)))

theorem base_zero (x v z : Vec) :
    reduced 0 (quad schouten x) v z (dcubic x v) (dcubic x z)
      (cross first x v/2) (cross second x v/2)
      (cross first x z/2) (cross second x z/2) = 0 := by
  have vel (i : Idx) : dcubic x (v+z) i = dcubic x v i+dcubic x z i := by
    unfold dcubic tri dot act; simp only [Pi.add_apply]; ring
  have nr (A : ZForm) : cross A x (v+z) = cross A x v+cross A x z := by
    unfold cross dot act; simp only [Pi.add_apply]; ring
  have e := degree_two_cancels x (v+z)
  have f := degree_two_cancels x v
  have g := degree_two_cancels x z
  simp only [dot,Pi.add_apply,vel,nr] at e
  unfold reduced dot at *
  linear_combination (e-f-g)/2

/-- The symbolic cubic derivative used in the zero identity is the derivative
    of the actual tangential seed, in every direction. -/
theorem seed_cubic_derivative (x v : Vec) (i : Idx) :
    HasDerivAt (fun t => cubic (line x v t) i) (dcubic x v i) 0 := by
  have hl : HasDerivAt (fun t => line x v t i) (v i) 0 := by
    simpa [line] using (hasDerivAt_const (0:ℝ) (x i)).add ((hasDerivAt_id (0:ℝ)).mul_const (v i))
  have ch := (tangent_deriv x v i).sub hl
  simpa [tangent] using ch

#print axioms gram_exact
#print axioms reduced_smooth
#print axioms base_zero
#print axioms seed_cubic_derivative
end
end Schlafli.ParameterBlowup
