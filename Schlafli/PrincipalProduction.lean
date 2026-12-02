import Schlafli.FullComposition
import Schlafli.FiniteHilbertEnergy

namespace Schlafli.PrincipalProduction
open FourierCoupling FullComposition GalerkinCoercivity FiniteHilbertEnergy
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def dagger (P : Kernel E) (m k : Freq) := ContinuousLinearMap.adjoint (P k m)

/-- Transposition exchanges the two finite frequency sums; the inner space has
the complex Hilbert adjoint and the energy uses its real part. -/
theorem move_adjoint (W : Finset Freq) (P : Kernel E) (u v : Freq → E) :
    quadratic W (applyK W P u) v = quadratic W u (applyK W (dagger P) v) := by
  simp only [quadratic, applyK, sum_inner, inner_sum, Complex.re_sum, dagger,
    ContinuousLinearMap.adjoint_inner_right]
  rw [Finset.sum_comm]

def product (W : Finset Freq) (Q P : Kernel E) (m k : Freq) :=
  ∑ n ∈ W, (Q m n).comp (P n k)

omit [CompleteSpace E] in
theorem apply_product (W : Finset Freq) (Q P : Kernel E) (u : Freq → E) (m : Freq) :
    applyK W Q (applyK W P u) m = applyK W (product W Q P) u m := by
  simp only [applyK, product, map_sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]

theorem finite_rate (W : Finset Freq) (Q P : Kernel E) (u : Freq → E) :
    spatialRate W Q u (applyK W P u) =
      quadratic W u (applyK W (fun m k => product W Q P m k + product W (dagger P) Q m k) u) := by
  rw [spatialRate,move_adjoint]
  unfold quadratic
  simp only [apply_product]
  simp only [applyK, ContinuousLinearMap.add_apply,
    Finset.sum_add_distrib, inner_add_right, Complex.add_re]

/-- Taking the Hermitian part of an arbitrary quantization does not change
its real energy production, even if its pointwise quantization is not
self-adjoint. -/
def hermitianPart (Q : Kernel E) (m k : Freq) :=
  ((2:ℂ)⁻¹) • (Q m k + dagger Q m k)

theorem rate_adjoint (W : Finset Freq) (Q : Kernel E) (u v : Freq → E) :
    spatialRate W (dagger Q) u v = spatialRate W Q u v := by
  have swap (f g : Freq → E) : quadratic W f g = quadratic W g f :=
    Finset.sum_congr rfl fun m _ => inner_re_symm (𝕜 := ℂ) (f m) (g m)
  unfold spatialRate
  rw [← move_adjoint, ← move_adjoint, swap (applyK W Q u) v, swap (applyK W Q v) u, add_comm]

theorem rate_hermitianPart (W : Finset Freq) (Q : Kernel E) (u v : Freq → E) :
    spatialRate W (hermitianPart Q) u v = spatialRate W Q u v := by
  have half (x y : Freq → E) :
      quadratic W x (applyK W (hermitianPart Q) y) =
        (quadratic W x (applyK W Q y) + quadratic W x (applyK W (dagger Q) y))/2 := by
    unfold quadratic
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [applyK, hermitianPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ← Finset.smul_sum, Finset.sum_add_distrib, inner_smul_right, inner_add_right]
    norm_num [Complex.add_re, Complex.mul_re]
    ring
  have h := rate_adjoint W Q u v
  unfold spatialRate at h ⊢
  rw [half, half]
  linarith

def generator (σ : Freq → ℝ) (A : Channel → Op E) (m k : Freq) : Op E :=
  ∑ j : Fin 2, ((σ m*σ k:ℝ):ℂ) • lCell A j m k

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem filtered_cells (W : Finset Freq) (σ : Freq → ℝ) (A : Channel → Op E)
    (H : Freq → Freq → Op E) (m k : Freq) :
    product W (qCell H) (generator σ A) m k +
        product W (dagger (generator σ A)) (qCell H) m k =
      ∑ c ∈ Finset.univ ×ˢ W, filtered σ A H m k c := by
  classical
  ext x
  simp only [product, generator, dagger, Finset.sum_product, filtered, leftCell, rightCell,
    map_sum, map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    Finset.sum_add_distrib, map_smul, RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  congr 1
  · rw [Finset.sum_comm]
    rfl
  · rw [Finset.sum_comm]
    simp only [mul_comm]
    rfl

/-- The rate for the Hermitian part of the symmetrizer is now expressed by
the actual unrestricted principal kernel and the full boundary commutators. -/
theorem principal_production (W : Finset Freq) (σ : Freq → ℝ) (out : ∀ n ∉ W, σ n = 0)
    (A : Channel → Op E) (H : Freq → Freq → Op E) (u : Freq → E)
    {v : Freq → ℝ} (hv : Bounds H v) (vs : Summable v) (asum : Summable (FourierCoupling.mass A)) :
    spatialRate W (hermitianPart (qCell H)) u (applyK W (generator σ A) u) =
      quadratic W u (applyK W (fun m k =>
        (σ m*σ k) • fullKernel A H m k + ∑' c, commutators σ A H m k c) u) := by
  rw [rate_hermitianPart, finite_rate]
  have eq (m k : Freq) := (filtered_cells W σ A H m k).trans
    (finite_filtered_identity A H hv vs asum m k σ W out).2
  simp only [eq]

/-- The quantization adjoint shifts the symbol's spatial and direction
indices. Taking only the pointwise matrix adjoint would miss that shift. -/
def adjSymbol (H : Freq → Freq → Op E) (a k : Freq) :=
  ContinuousLinearMap.adjoint (H (-a) (k+a))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem adj_symbol_cell (H : Freq → Freq → Op E) (m k : Freq) :
    qCell (adjSymbol H) m k = dagger (qCell H) m k := by
  simp only [qCell, adjSymbol, dagger, neg_sub, add_sub_cancel]

def leftDefect (σ : Freq → ℝ) (A : Channel → Op E) (H : Freq → Freq → Op E)
    (c : Channel) (m k : Freq) := ((σ c.2 - σ m)*σ k) • leftCell A H m k c

theorem defects_adjoint (σ : Freq → ℝ) (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) (c : Channel) : commutators σ A H m k c =
    leftDefect σ A H c m k + dagger (leftDefect σ A (adjSymbol H) c) m k := by
  simp only [commutators, leftDefect, dagger, leftCell, rightCell, adj_symbol_cell,
    RCLike.real_smul_eq_coe_smul (K:=ℂ), map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rw [mul_comm (σ m) (σ c.2 - σ k)]
  congr 1
  congr 1
  exact (Complex.conj_ofReal _).symm

theorem two_real_defects (W : Finset Freq) (σ : Freq → ℝ) (A : Channel → Op E)
    (H : Freq → Freq → Op E) (u : Freq → E) (c : Channel) :
    quadratic W u (applyK W (fun m k => commutators σ A H m k c) u) =
      quadratic W u (applyK W (leftDefect σ A H c) u) +
      quadratic W u (applyK W (leftDefect σ A (adjSymbol H) c) u) := by
  have adj (F : Kernel E) : quadratic W u (applyK W (dagger F) u) = quadratic W u (applyK W F u) := by
    rw [← move_adjoint]
    exact Finset.sum_congr rfl fun m _ => inner_re_symm (𝕜 := ℂ) _ _
  simp only [defects_adjoint, quadratic, applyK, ContinuousLinearMap.add_apply, Finset.sum_add_distrib,
    inner_add_right, Complex.add_re]
  congr 1
  exact adj _

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem hasSum_pair (W : Finset Freq) (u : Freq → E)
    (F : Channel → Kernel E) (L : Kernel E) (hs : ∀ m k, HasSum (fun c => F c m k) (L m k)) :
    HasSum (fun c => quadratic W u (applyK W (F c) u)) (quadratic W u (applyK W L u)) := by
  have cell (m k : Freq) : HasSum (fun c => (⟪u m, F c m k (u k)⟫_ℂ).re)
      (⟪u m, L m k (u k)⟫_ℂ).re := by
    let form : Op E →+ ℝ := {
      toFun := fun P => (⟪u m, P (u k)⟫_ℂ).re
      map_zero' := by simp
      map_add' := by intro X Y; simp [inner_add_right] }
    have cont : Continuous form := Complex.continuous_re.comp
      (continuous_const.inner (continuous_eval_const (u k)))
    exact (hs m k).map form cont
  simpa only [quadratic, applyK, inner_sum, Complex.re_sum] using
    (hasSum_sum fun m (_ : m ∈ W) => hasSum_sum fun k (_ : k ∈ W) => cell m k)

/-- At the level of the actual real quadratic energy, both boundary defects
are left commutators, one for Q and one for Q*. This is the form in which the
uniform all-intermediate-mode commutator estimate is used twice. -/
theorem all_defect_forms (W : Finset Freq) (σ : Freq → ℝ) (out : ∀ n ∉ W, σ n = 0)
    (A : Channel → Op E) (H : Freq → Freq → Op E) (u : Freq → E)
    {v : Freq → ℝ} (hv : Bounds H v) (vs : Summable v) (asum : Summable (FourierCoupling.mass A)) :
    HasSum (fun c => quadratic W u (applyK W (leftDefect σ A H c) u) +
      quadratic W u (applyK W (leftDefect σ A (adjSymbol H) c) u))
      (quadratic W u (applyK W (fun m k => ∑' c, commutators σ A H m k c) u)) := by
  have h := hasSum_pair W u (fun c m k => commutators σ A H m k c) _
    (fun m k => (finite_filtered_identity A H hv vs asum m k σ W out).1.hasSum)
  simpa only [two_real_defects] using h

#print axioms move_adjoint
#print axioms rate_hermitianPart
#print axioms principal_production
#print axioms two_real_defects
#print axioms all_defect_forms
end
end Schlafli.PrincipalProduction
