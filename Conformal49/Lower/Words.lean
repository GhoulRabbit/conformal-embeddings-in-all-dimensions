import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Matrix.Notation

namespace Conformal49.DirectionalJetWords
open Set Filter
open scoped ContDiff Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def dir (v : E) (f : E→F) (x : E) := fderiv ℝ f x v

/-- The first letter is the outermost constant direction. -/
def word : List E → (E→F) → E→F
  | [], f => f
  | v::s, f => dir v (word s f)

@[simp] theorem word_nil (f : E→F) : word [] f = f := rfl
@[simp] theorem word_cons (v : E) (s : List E) (f : E→F) :
    word (v::s) f = dir v (word s f) := rfl

theorem word_append (s t : List E) (f : E→F) : word (s++t) f = word s (word t f) := by
  induction s with
  | nil => rfl
  | cons v s ih => simp only [List.cons_append,word_cons,ih]

theorem dir_smooth {Ω : Set E} {f : E→F} (op : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (v : E) :
    ContDiffOn ℝ ∞ (dir v f) Ω :=
  (hf.fderiv_of_isOpen op (m:=∞) (by simp)).clm_apply contDiffOn_const

theorem word_smooth {Ω : Set E} {f : E→F} (op : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (s : List E) :
    ContDiffOn ℝ ∞ (word s f) Ω := by
  induction s with
  | nil => exact hf
  | cons v s ih => exact dir_smooth op ih v

private theorem second {f : E→F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    dir v (dir w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  let L := ContinuousLinearMap.apply ℝ F w
  have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl
  change fderiv ℝ (L ∘ fderiv ℝ f) x v=_
  rw [fderiv_comp x L.differentiableAt d,L.fderiv]
  rfl

/-- Adjacent exchange uses only real C² symmetry at the point. -/
theorem swap {f : E→F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    dir v (dir w f) x = dir w (dir v f) x := by
  rw [second hf,second hf]
  exact hf.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) v w

theorem dir_congr {Ω : Set E} (op : IsOpen Ω) {f g : E→F} (h : EqOn f g Ω) (v : E) :
    EqOn (dir v f) (dir v g) Ω := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact h hy
  exact congrArg (fun L : E →L[ℝ] F => L v) he.fderiv_eq

/-- Any permutation of a finite word of fixed directions gives the same
derivative on the original open set for every real C∞ function. -/
theorem perm {Ω : Set E} {f : E→F} (op : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {s t : List E} (p : s.Perm t) : EqOn (word s f) (word t f) Ω := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons v _ ih => exact dir_congr op ih v
  | swap v w s =>
    intro x hx
    exact swap ((word_smooth op hf s).contDiffAt (op.mem_nhds hx)) _ _
  | trans _ _ ih ij => exact fun x hx => (ih hx).trans (ij hx)

end
end Conformal49.DirectionalJetWords

