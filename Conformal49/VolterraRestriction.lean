import Conformal49.VolterraEquation

/-! Restricting a Volterra solution to an initial fraction of the time
interval gives exactly the rescaled equation, including its initial data. -/
namespace Conformal49.VolterraRestriction
open Set Filter TimeIntegration PathComposition VolterraEquation
open scoped Topology Interval ContDiff
noncomputable section

def fraction (a s : Time) : Time := ⟨(s:ℝ)*a, mul_nonneg s.2.1 a.2.1,
  mul_le_one₀ s.2.2 a.2.1 a.2.2⟩

def scale {V : Type} [TopologicalSpace V] (a : Time) (v : Paths V) : Paths V :=
  ⟨fun s => v (fraction a s),v.continuous.comp
    ((continuous_subtype_val.mul continuous_const).subtype_mk _)⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem integral_scale (a : Time) (v : Paths V) :
    scale a (integralOp v) = (a:ℝ) • integralOp (scale a v) := by
  apply ContinuousMap.ext
  intro t
  change (∫ s in (0:ℝ)..((t:ℝ)*a), extend v s) = (a:ℝ) • ∫ s in (0:ℝ)..(t:ℝ), extend (scale a v) s
  have changeInput : (∫ s in (0:ℝ)..(t:ℝ), extend (scale a v) s) =
      ∫ s in (0:ℝ)..(t:ℝ), extend v (s*a) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    have h : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.2.2⟩
    have h' : s*(a:ℝ) ∈ Icc (0:ℝ) 1 := (fraction a ⟨s,h⟩).2
    simp only [extend,projIcc_of_mem zero_le_one h,projIcc_of_mem zero_le_one h']
    rfl
  rw [changeInput,intervalIntegral.smul_integral_comp_mul_right]
  simp

theorem op_scale (a : Time) (A : Paths (End V)) (u : Paths V) :
    scale a (op A u) = op ((a:ℝ) • scale a A) (scale a u) := by
  change scale a (integralOp (applyField A u)) = integralOp (applyField ((a:ℝ) • scale a A) (scale a u))
  rw [integral_scale,← map_smul]
  congr 1

theorem solution_scale (a : Time) (A : Paths (End V)) (x : V) :
    scale a (solve A (constantPath x)) = solve ((a:ℝ) • scale a A) (constantPath x) := by
  apply VolterraEquation.unique
  calc
    scale a (solve A (constantPath x)) = scale a (constantPath x + op A (solve A (constantPath x))) :=
      congrArg (scale a) (equation _ _)
    _ = constantPath x + scale a (op A (solve A (constantPath x))) := rfl
    _ = _ := congrArg (fun v : Paths V => constantPath x+v) (op_scale a _ _)

end
end Conformal49.VolterraRestriction
