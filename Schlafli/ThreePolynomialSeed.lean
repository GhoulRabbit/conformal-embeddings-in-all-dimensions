import Schlafli.ThreeReferenceData
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

namespace Schlafli.ThreePolynomialSeed
noncomputable section
open ThreeReferenceData
abbrev Vec := Fin 3 → ℝ

def dot (x v : Vec) : ℝ := x 0*v 0+x 1*v 1+x 2*v 2
def act (A : ZForm) (x : Vec) (i : Fin 3) : ℝ :=
  (A i 0 : ℝ)*x 0+(A i 1 : ℝ)*x 1+(A i 2 : ℝ)*x 2
def line (x v : Vec) (s : ℝ) (i : Fin 3) : ℝ := x i+s*v i
def scale (r : ℝ) (x : Vec) (i : Fin 3) : ℝ := r*x i
def quad (A : ZForm) (x : Vec) : ℝ := dot x (act A x)
def cross (A : ZForm) (x v : Vec) : ℝ := dot v (act A x)+dot x (act A v)

-- Unnormalised trilinear expression whose diagonal is six times the correction.
def tri (x y z : Vec) (i : Fin 3) : ℝ :=
  dot x y * act schouten z i - 2*dot x (act schouten y)*z i -
  dot x (act first y)*act first z i - dot x (act second y)*act second z i
def cubic (x : Vec) (i : Fin 3) : ℝ := tri x x x i/6
def dcubic (x v : Vec) (i : Fin 3) : ℝ :=
  (tri v x x i + tri x v x i + tri x x v i)/6
def tangent (x : Vec) (i : Fin 3) : ℝ := x i+cubic x i
def normal (A : ZForm) (x : Vec) : ℝ := quad A x/2
def factor (x : Vec) : ℝ := 1+quad schouten x

private theorem tri_line1 (x v y z : Vec) (s : ℝ) (i : Fin 3) :
    tri (line x v s) y z i = tri x y z i+s*tri v y z i := by
  unfold tri dot line; ring
private theorem tri_line2 (x y v z : Vec) (s : ℝ) (i : Fin 3) :
    tri x (line y v s) z i = tri x y z i+s*tri x v z i := by
  unfold tri dot act line; ring
private theorem tri_line3 (x y z v : Vec) (s : ℝ) (i : Fin 3) :
    tri x y (line z v s) i = tri x y z i+s*tri x y v i := by
  unfold tri act line; ring

private theorem polynomial_deriv (a b c d : ℝ) :
    HasDerivAt (fun s : ℝ => a+s*b+s^2*c+s^3*d) b 0 := by
  simpa using ((((hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).mul_const b)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const c)).add ((hasDerivAt_pow 3 (0:ℝ)).mul_const d))

theorem tangent_deriv (x v : Vec) (i : Fin 3) :
    HasDerivAt (fun s => tangent (line x v s) i) (v i+dcubic x v i) 0 := by
  have expansion : (fun s => tangent (line x v s) i) =
      (fun s : ℝ => tangent x i+s*(v i+dcubic x v i)+s^2*dcubic v x i+s^3*cubic v i) := by
    funext s
    simp only [tangent,cubic,dcubic,tri_line1,tri_line2,tri_line3]
    unfold line
    ring
  rw [expansion]
  exact polynomial_deriv _ _ _ _

theorem normal_deriv (A : ZForm) (x v : Vec) :
    HasDerivAt (fun s => normal A (line x v s)) (cross A x v/2) 0 := by
  have expansion : (fun s => normal A (line x v s)) =
      (fun s : ℝ => normal A x+s*(cross A x v/2)+s^2*normal A v+s^3*0) := by
    funext s; unfold normal quad cross dot act line; ring
  rw [expansion]
  exact polynomial_deriv _ _ _ _

theorem degree_two_cancels (x v : Vec) :
    quad schouten x * dot v v + 2*dot v (dcubic x v) +
      (cross first x v/2)^2 + (cross second x v/2)^2 = 0 := by
  have p : schouten = symmetric (-1:ℤ) 4 (-3) (-1) (-3) (-4) := by decide
  norm_num [quad,dot,dcubic,tri,cross,act,p,first,second,symmetric]
  ring

-- Evaluate the true directional derivatives of all five components at r*x.
noncomputable def induced (x v : Vec) : ℝ :=
  let t : Vec := fun i => deriv (fun s => tangent (line x v s) i) 0
  dot t t + (deriv (fun s => normal first (line x v s)) 0)^2 +
    (deriv (fun s => normal second (line x v s)) 0)^2

private theorem dcubic_scale (r : ℝ) (x v : Vec) (i : Fin 3) :
    dcubic (scale r x) v i = r^2*dcubic x v i := by
  unfold dcubic tri dot act scale; ring
private theorem cross_scale (r : ℝ) (A : ZForm) (x v : Vec) :
    cross A (scale r x) v = r*cross A x v := by unfold cross dot act scale; ring
private theorem factor_scale (r : ℝ) (x : Vec) :
    factor (scale r x) = 1+r^2*quad schouten x := by unfold factor quad dot act scale; ring

/-- Exact degree-four factor, uniform for all rays and all tangent vectors.
    The multiplier of r^4 is an explicitly displayed polynomial in r,x,v. -/
theorem metric_remainder (r : ℝ) (x v : Vec) :
    factor (scale r x)*induced (scale r x) v - dot v v =
    r^4*((1+r^2*quad schouten x)*dot (dcubic x v) (dcubic x v) -
      (quad schouten x)^2*dot v v) := by
  simp only [induced,(tangent_deriv _ _ _).deriv,(normal_deriv _ _ _).deriv,
    dcubic_scale,cross_scale,factor_scale]
  have e := degree_two_cancels x v
  unfold dot at e ⊢
  linear_combination (r^2 + r^4*quad schouten x) * e

#print axioms metric_remainder
end
end Schlafli.ThreePolynomialSeed
