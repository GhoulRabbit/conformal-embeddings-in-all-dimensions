import Conformal49.CKNormalForm
import Schlafli.DirectionalJetWords

/-! First and second directional derivatives of the target metric exp(2u)g.
Everything is local to an open set. -/
namespace Conformal49.ScaledMetricJets
open Schlafli.DirectionalJetWords
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scale (u : E → ℝ) (x : E) := Real.exp (2*u x)
def scaled (u g : E → ℝ) (x : E) := scale u x * g x

private theorem mul_dir (f g : E → ℝ) {x : E} (a : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir a (fun y => f y*g y) x = dir a f x * g x + f x * dir a g x := by
  unfold dir
  rw [fderiv_mul hf hg]
  simp [mul_comm, add_comm]

private theorem add_dir (f g : E → ℝ) {x : E} (a : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir a (fun y => f y+g y) x = dir a f x + dir a g x := by
  simp [dir, fderiv_add hf hg]

private theorem scale_dir (u : E → ℝ) {x : E} (a : E) (hu : DifferentiableAt ℝ u x) :
    dir a (scale u) x = scale u x * (2*dir a u x) := by
  have d := ((hu.hasFDerivAt.const_mul (2 : ℝ)).exp).fderiv
  change (fderiv ℝ (fun y => Real.exp (2*u y)) x) a = _
  rw [d]
  rfl

theorem first {Ω : Set E} (ho : IsOpen Ω) {u g : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (a : E) {x : E} (hx : x ∈ Ω) :
    dir a (scaled u g) x = scale u x * (dir a g x + 2*dir a u x*g x) := by
  have hdu := (hu.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hdg := (hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (scale u) x := (hdu.const_mul _).exp
  unfold scaled
  rw [mul_dir _ _ a hs hdg, scale_dir u a hdu]
  ring

theorem second {Ω : Set E} (ho : IsOpen Ω) {u g : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (a b : E) {x : E} (hx : x ∈ Ω) :
    dir a (dir b (scaled u g)) x =
      scale u x * (dir a (dir b g) x + 2*dir a u x*dir b g x +
        2*dir b u x*dir a g x +
        (4*dir a u x*dir b u x + 2*dir a (dir b u) x)*g x) := by
  have dif {f : E → ℝ} (s : ContDiffOn ℝ ∞ f Ω) : DifferentiableAt ℝ f x :=
    (s.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hdu := dif hu
  have hdg := dif hg
  have d1 := dif (dir_smooth ho hu b)
  have d2 := dif (dir_smooth ho hg b)
  have hs : DifferentiableAt ℝ (scale u) x := (hdu.const_mul _).exp
  have h2 : DifferentiableAt ℝ (fun y => 2*dir b u y) x := d1.const_mul _
  have eqOn : Set.EqOn (dir b (scaled u g))
      (fun y => scale u y * (dir b g y + 2*dir b u y*g y)) Ω :=
    fun _ hy => first ho hu hg b hy
  have ident := dir_congr ho eqOn a hx
  rw [ident, mul_dir _ _ a hs (d2.add (h2.mul hdg)), scale_dir u a hdu,
    add_dir _ _ a d2 (h2.mul hdg), mul_dir _ _ a h2 hdg,
    mul_dir (fun _ => (2:ℝ)) _ a (differentiableAt_const 2) d1]
  simp [dir]
  ring

end
end Conformal49.ScaledMetricJets
