import Schlafli.ParameterBlowup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

namespace Schlafli.ParameterVariation
noncomputable section
abbrev T := Fin 3 → ℝ
abbrev N := Fin 2 → ℝ
def dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ := ∑ i,u i*v i

private theorem affine (c d : ℝ) :
    HasDerivAt (fun t : ℝ => c+t*d) d 0 := by
  simpa using (hasDerivAt_const (0:ℝ) c).add ((hasDerivAt_id (0:ℝ)).mul_const d)

private theorem dDot {ι : Type*} [Fintype ι] (u v du dv : ι → ℝ) :
    HasDerivAt (fun t : ℝ => dot (fun i => u i+t*du i) (fun i => v i+t*dv i))
      (dot du v + dot u dv) 0 := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    (affine (u i) (du i)).mul (affine (v i) (dv i)))
  simpa [dot,Finset.sum_add_distrib] using h

/-- C is the finite part of the unscaled Gram expression (G = I+s C).
The vectors e,f are tangent directions, u,v are tangential derivative rows,
and n,m are normal derivative rows. -/
def finite (s : ℝ) (e f u v : T) (n m : N) :=
  dot e v + dot u f + dot n m + s*dot u v

def normalized (s w : ℝ) (e f u v : T) (n m : N) :=
  w*dot e f+(1+s*w)*finite s e f u v n m

theorem same_reduced (s w : ℝ) (e f u v : T) (n m : N) :
    normalized s w e f u v n m =
      ParameterBlowup.reduced s w e f u v (n 0) (n 1) (m 0) (m 1) := by
  simp only [normalized, finite, dot, ParameterBlowup.reduced,
    ThreePolynomialSeed.dot, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Actual derivative, including the independent parameter variation σ.
There is no division by s anywhere in this identity. -/
theorem joint_variation (s w σ b : ℝ) (e f u v du dv : T) (n m dn dm : N) :
    HasDerivAt
      (fun t : ℝ => normalized (s+t*σ) (w+t*b) e f
        (fun i => u i+t*du i) (fun i => v i+t*dv i)
        (fun i => n i+t*dn i) (fun i => m i+t*dm i))
      (b*(dot e f+s*finite s e f u v n m) +
       (1+s*w)*(dot e dv+dot du f+dot dn m+dot n dm+s*(dot du v+dot u dv)) +
       σ*(w*finite s e f u v n m+(1+s*w)*dot u v)) 0 := by
  have hc := (((dDot e v (fun _ => 0) dv).add (dDot u f du (fun _ => 0))).add
      (dDot n m dn dm)).add ((affine s σ).mul (dDot u v du dv))
  have hz := ((affine w b).mul_const (dot e f)).add
    (((hasDerivAt_const (0:ℝ) 1).add ((affine s σ).mul (affine w b))).mul hc)
  have zT (v : T) : dot (fun _ => 0) v=0 := by simp [dot]
  have zT' (v : T) : dot v (fun _ => 0)=0 := by simp [dot]
  convert hz using 1
  · simp [normalized,finite]
  · simp [finite,zT,zT']
    ring

#print axioms same_reduced
#print axioms joint_variation
end
end Schlafli.ParameterVariation
