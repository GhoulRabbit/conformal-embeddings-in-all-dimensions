import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The unit-time integral and the constant path as bounded linear maps. -/
namespace Conformal49.TimeIntegration
open Set MeasureTheory
open scoped Interval Topology
noncomputable section

abbrev Time := Icc (0:ℝ) 1
abbrev Paths (E : Type) [TopologicalSpace E] := C(Time,E)
def zeroTime : Time := ⟨0,by simp⟩
def oneTime : Time := ⟨1,by simp⟩
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extend (u : Paths E) (t : ℝ) := u (projIcc 0 1 zero_le_one t)
omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extend_cont (u : Paths E) : Continuous (extend u) := u.continuous.comp continuous_projIcc

def integralPath (u : Paths E) : Paths E :=
  ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), extend u s,
    (continuous_iff_continuousAt.mpr (fun t =>
      ((extend_cont u).integral_hasStrictDerivAt 0 t).continuousAt)).comp continuous_subtype_val⟩

theorem integralPath_bound (u : Paths E) : ‖integralPath u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (t:ℝ))
    (f := extend u) (C := ‖u‖) (fun s _ => u.norm_coe_le_norm _)
  exact bound.trans (by rw [sub_zero,abs_of_nonneg t.2.1]; exact mul_le_of_le_one_right (norm_nonneg _) t.2.2)

def integralOp : Paths E →L[ℝ] Paths E := by
  let L : Paths E →ₗ[ℝ] Paths E :=
    { toFun := integralPath
      map_add' := by
        intro u v
        ext t
        exact intervalIntegral.integral_add ((extend_cont u).intervalIntegrable ..) ((extend_cont v).intervalIntegrable ..)
      map_smul' := by
        intro c u
        ext t
        exact intervalIntegral.integral_smul c (extend u) }
  exact L.mkContinuous 1 (fun u => by simpa using integralPath_bound u)

def constantPath : E →L[ℝ] Paths E := by
  let L : E →ₗ[ℝ] Paths E :=
    { toFun := ContinuousMap.const Time
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl }
  refine L.mkContinuous 1 (fun u => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le (L u) (norm_nonneg _)).mpr (fun _ => le_rfl)

theorem initial_integral (u : Paths E) : integralOp u zeroTime = 0 := by
  change (∫ s in (0:ℝ)..0, extend u s) = 0
  exact intervalIntegral.integral_same

theorem integral_derivative (u : Paths E) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (extend (integralOp u)) (extend u s) s := by
  have h := ((extend_cont u).integral_hasStrictDerivAt 0 s).hasDerivAt
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  unfold extend
  rw [projIcc_of_mem zero_le_one (show t ∈ Icc 0 1 from ⟨ht.1.le,ht.2.le⟩)]
  rfl

end
end Conformal49.TimeIntegration
