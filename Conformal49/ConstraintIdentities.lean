import Schlafli.DirectionalJetWords
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! Derivation of the metric-error evolution from the two geometric evolution
equations. All derivatives are ambient Fréchet derivatives along constant
coordinate directions on an open domain. -/
namespace Conformal49.ConstraintIdentities

open Set Schlafli.DirectionalJetWords
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def errorField (F : X → V) (h : X → ℝ) (a b : X) (x : X) : ℝ :=
  ⟪dir a F x, dir b F x⟫ - h x

def auxField (F : X → V) (Γ : X → ℝ) (t a b : X) (x : X) : ℝ :=
  ⟪dir a (dir b F) x, dir t F x⟫ - Γ x

private theorem product_rate {f g : X → V} {h : X → ℝ} {x : X}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (dh : DifferentiableAt ℝ h x) (v : X) :
    dir v (fun z => ⟪f z, g z⟫ - h z) x =
      ⟪f x, dir v g x⟫ + ⟪dir v f x, g x⟫ - dir v h x := by
  unfold dir
  rw [fderiv_sub (df.inner ℝ dg) dh, ContinuousLinearMap.sub_apply,
    fderiv_inner_apply ℝ df dg]

private theorem first_smooth {Ω : Set X} (ho : IsOpen Ω) {F : X → V}
    (hf : ContDiffOn ℝ ∞ F Ω) {x : X} (hx : x ∈ Ω) (a : X) :
    DifferentiableAt ℝ (dir a F) x :=
  ((dir_smooth ho hf a).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

theorem error_rate {Ω : Set X} (ho : IsOpen Ω) {F : X → V}
    (hf : ContDiffOn ℝ ∞ F Ω) {h : X → ℝ} {x : X} (hx : x ∈ Ω)
    (dh : DifferentiableAt ℝ h x) (v a b : X) :
    dir v (errorField F h a b) x =
      ⟪dir a F x, dir v (dir b F) x⟫ +
      ⟪dir v (dir a F) x, dir b F x⟫ - dir v h x :=
  product_rate (first_smooth ho hf hx a) (first_smooth ho hf hx b) dh v

theorem normal_rate {Ω : Set X} (ho : IsOpen Ω) {F : X → V}
    (hf : ContDiffOn ℝ ∞ F Ω) {h : X → ℝ} {x : X} (hx : x ∈ Ω)
    (dh : DifferentiableAt ℝ h x) (t : X)
    (evol : ⟪dir t (dir t F) x, dir t F x⟫ = dir t h x / 2) :
    dir t (errorField F h t t) x = 0 := by
  rw [error_rate ho hf hx dh, real_inner_comm (dir t (dir t F) x), evol]
  ring

theorem mixed_rate {Ω : Set X} (ho : IsOpen Ω) {F : X → V}
    (hf : ContDiffOn ℝ ∞ F Ω) {h₀ h₁ : X → ℝ} {x : X} (hx : x ∈ Ω)
    (dh₀ : DifferentiableAt ℝ h₀ x) (dh₁ : DifferentiableAt ℝ h₁ x) (t a : X)
    (evol : ⟪dir t (dir t F) x, dir a F x⟫ = dir t h₁ x - dir a h₀ x / 2) :
    dir t (errorField F h₁ t a) x = dir a (errorField F h₀ t t) x / 2 := by
  rw [error_rate ho hf hx dh₁, error_rate ho hf hx dh₀, evol,
    swap (hf.contDiffAt (ho.mem_nhds hx)) t a,
    real_inner_comm (dir a (dir t F) x)]
  ring

theorem tangent_rate {Ω : Set X} (ho : IsOpen Ω) {F : X → V}
    (hf : ContDiffOn ℝ ∞ F Ω) {hab hat hbt : X → ℝ} {x : X} (hx : x ∈ Ω)
    (dhab : DifferentiableAt ℝ hab x) (dhat : DifferentiableAt ℝ hat x)
    (dhbt : DifferentiableAt ℝ hbt x) (t a b : X) :
    dir t (errorField F hab a b) x =
      dir a (errorField F hbt b t) x + dir b (errorField F hat a t) x -
      2 * auxField F (fun y => (dir a hbt y + dir b hat y - dir t hab y) / 2) t a b x := by
  have hs := hf.contDiffAt (ho.mem_nhds hx)
  rw [error_rate ho hf hx dhab, error_rate ho hf hx dhbt, error_rate ho hf hx dhat]
  unfold auxField
  rw [swap hs t a, swap hs t b, swap hs b a, real_inner_comm (dir a (dir t F) x)]
  ring

private theorem square_second {Ω : Set X} (ho : IsOpen Ω) {u : X → V} {h : X → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hh : ContDiffOn ℝ ∞ h Ω) {x : X} (hx : x ∈ Ω)
    (a b : X) :
    dir a (dir b (fun z => ⟪u z, u z⟫ - h z)) x =
      2 * (⟪dir a (dir b u) x, u x⟫ + ⟪dir b u x, dir a u x⟫) -
        dir a (dir b h) x := by
  have du (z) (hz : z ∈ Ω) : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have dh (z) (hz : z ∈ Ω) : DifferentiableAt ℝ h z :=
    (hh.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have loc : EqOn (dir b (fun z => ⟪u z, u z⟫ - h z))
      (fun z => ⟪dir b u z, u z⟫ + ⟪dir b u z, u z⟫ - dir b h z) Ω := by
    intro z hz
    dsimp only
    rw [product_rate (du z hz) (du z hz) (dh z hz), real_inner_comm (dir b u z)]
  rw [dir_congr ho loc a hx]
  have dv := first_smooth ho hu hx b
  have di := dv.inner ℝ (du x hx)
  change fderiv ℝ (fun z => ⟪dir b u z, u z⟫ + ⟪dir b u z, u z⟫ - dir b h z) x a = _
  rw [fderiv_sub (di.add di) (first_smooth ho hh hx b), ContinuousLinearMap.sub_apply,
    fderiv_add di di, ContinuousLinearMap.add_apply, fderiv_inner_apply ℝ dv (du x hx)]
  change (⟪dir b u x, dir a u x⟫ + ⟪dir a (dir b u) x, u x⟫) +
    (⟪dir b u x, dir a u x⟫ + ⟪dir a (dir b u) x, u x⟫) - dir a (dir b h) x = _
  ring

theorem auxiliary_rate {Ω : Set X} (ho : IsOpen Ω) {F : X → V}
    (hf : ContDiffOn ℝ ∞ F Ω) {h Γ : X → ℝ} (hh : ContDiffOn ℝ ∞ h Ω)
    {x : X} (hx : x ∈ Ω) (dΓ : DifferentiableAt ℝ Γ x) (t a b : X)
    (evol : ⟪dir t (dir t F) x, dir a (dir b F) x⟫ =
      ⟪dir a (dir t F) x, dir b (dir t F) x⟫ +
        dir t Γ x - dir a (dir b h) x / 2) :
    dir t (auxField F Γ t a b) x = dir a (dir b (errorField F h t t)) x / 2 := by
  have triple : dir t (dir a (dir b F)) x = dir a (dir b (dir t F)) x :=
    perm ho hf (List.Perm.swap a t [b] |>.trans (List.Perm.cons a (List.Perm.swap b t []))) hx
  unfold auxField errorField
  rw [product_rate (first_smooth ho (dir_smooth ho hf b) hx a)
      (first_smooth ho hf hx t) dΓ,
    square_second ho (dir_smooth ho hf t) hh hx,
    real_inner_comm (dir t (dir t F) x), evol, triple,
    real_inner_comm (dir a (dir t F) x)]
  ring

#print axioms normal_rate
#print axioms mixed_rate
#print axioms auxiliary_rate
#print axioms tangent_rate
end
end Conformal49.ConstraintIdentities
