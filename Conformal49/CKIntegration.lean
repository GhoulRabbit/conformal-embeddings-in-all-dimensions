import Conformal49.CKEvaluation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Time integration and its spatial derivatives on the very same Banach space
of convergent coefficient sequences. -/
namespace Conformal49.CKSeries
noncomputable section
open Finset Set Filter
open scoped Topology ContDiff ENNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def integrateAtom (t : ι) (m : Index ι) : E →L[ℝ] Space ι E :=
  ((degree m + 1 : ℕ) : ℝ)⁻¹ • singleL (m+axis t)

private theorem integrateAtom_bound (t : ι) (m : Index ι) :
    ‖integrateAtom (E:=E) t m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖((degree m + 1 : ℕ) : ℝ)⁻¹ • (lp.single 1 (m+axis t) v : Space ι E)‖ ≤ 1 * ‖v‖
  rw [← lp.single_smul,lp.norm_single (by norm_num : 0 < (1:ℝ≥0∞)),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by simp)) (norm_nonneg v)

def integrate (t : ι) : Space ι E →L[ℝ] Space ι E :=
  extendLinear (integrateAtom t) 1 (integrateAtom_bound t)

private theorem integrate_single (t : ι) (m : Index ι) (v : E) :
    integrate t (lp.single 1 m v) =
      ((degree m+1 : ℕ) : ℝ)⁻¹ • (lp.single 1 (m+axis t) v : Space ι E) :=
  extendLinear_single (integrateAtom (E:=E) t) 1 (integrateAtom_bound t) m v

private def mixedAtom (t i : ι) (m : Index ι) : E →L[ℝ] Space ι E :=
  if m i = 0 then 0 else singleL (m-axis i+axis t)

def mixed (t i : ι) : Space ι E →L[ℝ] Space ι E :=
  extendLinear (mixedAtom t i) 1 (fun m => by
    unfold mixedAtom
    split <;> first | simpa | exact norm_singleL _)

def evalRate (p : ι → ℝ) (i : ι) : Space ι E →L[ℝ] E :=
  fderiv ℝ (evaluation (E:=E)) p (Pi.single i 1)

theorem eval_deriv {p : ι → ℝ} (hp : p ∈ region ι) (a : Space ι E) (i : ι) :
    fderiv ℝ (fun z => evaluation z a) p (Pi.single i 1) = evalRate p i a := by
  let L := ContinuousLinearMap.apply ℝ E a
  change fderiv ℝ (L ∘ evaluation) p _ = _
  rw [fderiv_comp p L.differentiableAt (evaluation_analytic hp).differentiableAt,L.fderiv]
  rfl

private theorem evalRate_single {p : ι → ℝ} (hp : p ∈ region ι) (m : Index ι) (i : ι) (v : E)
    {D : ℝ} (hD : HasDerivAt (fun s : ℝ => monomial m (p+s • (Pi.single i 1 : ι → ℝ))) D 0) :
    evalRate p i (lp.single 1 m v) = D • v := by
  let e : ι → ℝ := Pi.single i 1
  let a : Space ι E := lp.single 1 m v
  have line : HasDerivAt (fun s : ℝ => p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add p
  have ev := (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp p
    (evaluation_analytic (E:=E) hp).differentiableAt.hasFDerivAt
  have line' : HasDerivAt (fun s : ℝ => evaluation (p+s • e) a) (evalRate p i a) 0 := by
    have H := ev.comp_hasDerivAt_of_eq 0 line (by simp)
    simpa [Function.comp_def,evalRate,e] using H
  apply line'.unique
  apply (hD.smul_const v).congr_of_eventuallyEq
  have hu : ∀ᶠ s : ℝ in 𝓝 0, p+s • e ∈ region ι :=
    line.continuousAt.preimage_mem_nhds (by simpa using region_open.mem_nhds hp)
  exact hu.mono fun s hs => evaluation_single hs m v

theorem integrate_time {p : ι → ℝ} (hp : p ∈ region ι) (t : ι) (a : Space ι E) :
    evalRate p t (integrate t a) = evaluation p a := by
  suffices (evalRate (E:=E) p t).comp (integrate t) = evaluation p from DFunLike.congr_fun this a
  apply linear_ext
  intro m v
  change evalRate p t (extendLinear _ _ _ (lp.single 1 m v)) = _
  rw [extendLinear_single]
  change evalRate (E:=E) p t (((degree m + 1 : ℕ) : ℝ)⁻¹ • lp.single 1 (m+axis t) v) =
    evaluation p (lp.single 1 m v)
  rw [map_smul,evalRate_single hp _ _ _ (monomial_step_deriv m t p),evaluation_single hp,
    smul_smul,inv_mul_cancel_left₀ (by positivity)]

theorem integrate_space {p : ι → ℝ} (hp : p ∈ region ι) {t i : ι} (hit : i ≠ t)
    (a : Space ι E) : evalRate p i (integrate t a) = evaluation p (mixed t i a) := by
  suffices (evalRate (E:=E) p i).comp (integrate t) = (evaluation p).comp (mixed t i) from
    DFunLike.congr_fun this a
  apply linear_ext
  intro m v
  change evalRate p i (extendLinear _ _ _ (lp.single 1 m v)) =
    evaluation p (extendLinear _ _ _ (lp.single 1 m v))
  rw [extendLinear_single,extendLinear_single]
  change evalRate (E:=E) p i (((degree m + 1 : ℕ) : ℝ)⁻¹ • lp.single 1 (m+axis t) v) =
    evaluation p (mixedAtom t i m v)
  rw [map_smul]
  by_cases hz : m i = 0
  · have h : (m+axis t) i = 0 := by simp [axis,Pi.single_eq_of_ne hit,hz]
    simp [evalRate_single hp _ _ _ (monomial_absent_deriv _ _ _ h),mixedAtom,hz]
  · let k := m - axis i + axis t
    have le : axis i ≤ m := by
      intro j
      by_cases h : j = i
      · subst j; simpa [axis] using Nat.one_le_iff_ne_zero.mpr hz
      · simp [axis,Pi.single_eq_of_ne h]
    have eq : k + axis i = m + axis t := by
      funext j
      change m j - axis i j + axis t j + axis i j = m j + axis t j
      rw [add_right_comm,Nat.sub_add_cancel (le j)]
    have deg : degree k = degree m := by
      have e := congrArg degree eq
      simpa using e
    have d := monomial_step_deriv k i p
    rw [eq,deg] at d
    rw [evalRate_single hp _ _ _ d,smul_smul,inv_mul_cancel_left₀ (by positivity)]
    simpa [mixedAtom,hz,singleL,k] using (evaluation_single hp k v).symm

set_option maxHeartbeats 650000 in
theorem integrate_trace {p : ι → ℝ} (hp : p ∈ region ι) {t : ι} (ht : p t = 0) (a : Space ι E) :
    evaluation p (integrate t a) = 0 := by
  have h : (evaluation (E:=E) p).comp (integrate t) = (0 : Space ι E →L[ℝ] E) := by
    apply linear_ext
    intro m v
    change evaluation (E:=E) p (integrate t (lp.single 1 m v)) = (0:E)
    rw [integrate_single,map_smul,evaluation_single hp,monomial,raw_add,raw_axis,ht,
      mul_zero,mul_zero,zero_smul,smul_zero]
  exact DFunLike.congr_fun h a

end
end Conformal49.CKSeries
