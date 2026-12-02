import Schlafli.FourActualSymbol
import Schlafli.PivotRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

namespace Schlafli.FourSymbolStability
open Schlafli.Characteristic
open scoped Topology
noncomputable section
abbrev X := Point ℝ
abbrev Coeff := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- Every coefficient of the reduced four-by-four system is allowed to vary. -/
def pencil (a : Coeff) (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ k, a i j k * x k
def polynomial (z : Coeff × X) : ℝ := (pencil z.1 z.2).det
def base : Coeff := CommonKernel.Q

theorem polynomial_smooth : ContDiff ℝ 1 polynomial := by
  rw [← contDiffOn_univ]
  apply PivotRegularity.determinant_on (fun z : Coeff × X => pencil z.1 z.2)
  intro i j
  unfold pencil
  apply ContDiffOn.sum
  intro k _
  rw [contDiffOn_univ]
  have h₁ : ContDiff ℝ 1 (Prod.fst : Coeff × X → Coeff) := contDiff_fst
  have h₂ : ContDiff ℝ 1 (Prod.snd : Coeff × X → X) := contDiff_snd
  exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp h₁ i) j) k).mul (contDiff_pi.mp h₂ k)

def unitVector (i : Fin 4) : X := fun j => if j = i then 1 else 0
def gradient (z : Coeff × X) : X :=
  fun i => fderiv ℝ polynomial z (0, unitVector i)

theorem gradient_continuous : Continuous gradient := by
  apply continuous_pi
  intro i
  exact (polynomial_smooth.continuous_fderiv le_rfl).clm_apply continuous_const

private theorem line_deriv (x : X) (i : Fin 4) :
    HasDerivAt (coordLine x i) (unitVector i) (x i) := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _

private theorem line_center (x : X) (i : Fin 4) : coordLine x i (x i) = x := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem gradient_eq (a : Coeff) (x : X) (i : Fin 4) :
    gradient (a,x) i = deriv (fun t => (pencil a (coordLine x i t)).det) (x i) := by
  have line := (hasDerivAt_const (x i) a).prodMk (line_deriv x i)
  have h := (polynomial_smooth.differentiable le_rfl (a,x)).hasFDerivAt
  exact (h.comp_hasDerivAt_of_eq _ line (by rw [line_center])).deriv.symm

theorem base_gradient_ne_zero (x : X) (hx : x ≠ 0) : gradient (base,x) ≠ 0 := by
  obtain ⟨i, hi⟩ := FourActualSymbol.nonzero_coordinate_derivative x hx
  intro h
  exact hi ((gradient_eq base x i).symm.trans (congrFun h i))

/-- A single positive lower bound works for every nearby coefficient pencil
and every frequency in a prescribed nonempty compact subset away from zero. -/
theorem uniform_gradient {K : Set X} (hK : IsCompact K) (hn : K.Nonempty) (hz : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in 𝓝 base, ∀ x ∈ K, δ < ‖gradient (a,x)‖ := by
  have hc : Continuous fun x : X => ‖gradient (base,x)‖ :=
    gradient_continuous.norm.comp (continuous_const.prodMk continuous_id)
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hn hc.continuousOn
  have pos : 0 < ‖gradient (base,m)‖ :=
    norm_pos_iff.mpr (base_gradient_ne_zero m (fun e => hz (e ▸ hm)))
  refine ⟨‖gradient (base,m)‖ / 2, half_pos pos, ?_⟩
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have hlt : ‖gradient (base,m)‖ / 2 < ‖gradient (base,x)‖ :=
    (half_lt_self pos).trans_le (hmin hx)
  exact (isOpen_lt continuous_const gradient_continuous.norm).mem_nhds hlt

/-- On one spatial neighborhood, the lower bound applies to all frequencies
in K simultaneously for the varying coefficients of any continuous field. -/
theorem uniform_for_field {Y : Type*} [TopologicalSpace Y] {y : Y}
    (a : Y → Coeff) (ha : ContinuousAt a y) (hb : a y = base)
    {K : Set X} (hK : IsCompact K) (hn : K.Nonempty) (hz : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in 𝓝 y, ∀ x ∈ K, δ < ‖gradient (a v,x)‖ := by
  obtain ⟨δ, hp, h⟩ := uniform_gradient hK hn hz
  rw [← hb] at h
  exact ⟨δ,hp,ha.tendsto.eventually h⟩

#print axioms gradient_eq
#print axioms uniform_gradient
#print axioms uniform_for_field
end
end Schlafli.FourSymbolStability
