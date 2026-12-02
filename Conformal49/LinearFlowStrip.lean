import Conformal49.VolterraSegments
import Conformal49.VolterraRestriction

/-! Linear systems, smooth in time and parameters, solved on the entire
prescribed strip with arbitrary smooth initial data. -/
namespace Conformal49.LinearFlowStrip
open Set Filter TimeIntegration VolterraEquation VolterraSegments VolterraRestriction
open scoped Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 800000

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def coeff (A : ℝ × P → End V) (z : ℝ × P) : Paths (End V) := z.1 • samples A z
def trajectory (A : ℝ × P → End V) (v : P → V) (z : ℝ × P) : Paths V :=
  solve (coeff A z) (constantPath (v z.2))
def endpoint (A : ℝ × P → End V) (v : P → V) (z : ℝ × P) := trajectory A v z oneTime

omit [CompleteSpace V] in
private theorem coeff_smooth {A : ℝ × P → End V} {T : ℝ} {B : Set P} (bo : IsOpen B)
    (sA : ContDiffOn ℝ ∞ A (domain T B)) : ContDiffOn ℝ ∞ (coeff A) (domain T B) := by
  unfold coeff
  exact (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := P)).contDiffOn.smul (samples_smooth bo sA)

omit [FiniteDimensional ℝ P] [ProperSpace P] [CompleteSpace V] in
private theorem initial_smooth {v : P → V} {T : ℝ} {B : Set P} (sv : ContDiffOn ℝ ∞ v B) :
    ContDiffOn ℝ ∞ (fun z : ℝ × P => constantPath (v z.2)) (domain T B) := by
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × P => v z.2) (domain T B) :=
    sv.comp contDiffOn_snd (fun _ hz => hz.2)
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V) (F := Paths V) constantPath).comp_contDiffOn h

private theorem trajectory_smooth {A : ℝ × P → End V} {v : P → V} {T : ℝ} {B : Set P} (bo : IsOpen B)
    (sA : ContDiffOn ℝ ∞ A (domain T B)) (sv : ContDiffOn ℝ ∞ v B) :
    ContDiffOn ℝ ∞ (trajectory A v) (domain T B) := by
  change ContDiffOn ℝ ∞ ((fun u : Paths (End V) × Paths V => solve u.1 u.2) ∘
    (fun z : ℝ × P => (coeff A z,constantPath (v z.2)))) (domain T B)
  exact (solve_smooth (V := V)).comp_contDiffOn ((coeff_smooth bo sA).prodMk (initial_smooth sv))

theorem smooth {A : ℝ × P → End V} {v : P → V} {T : ℝ} {B : Set P} (bo : IsOpen B)
    (sA : ContDiffOn ℝ ∞ A (domain T B)) (sv : ContDiffOn ℝ ∞ v B) :
    ContDiffOn ℝ ∞ (endpoint A v) (domain T B) := by
  let ev : Paths V →L[ℝ] V := ContinuousMap.evalCLM ℝ (M := V) oneTime
  change ContDiffOn ℝ ∞ (ev ∘ trajectory A v) (domain T B)
  exact ev.contDiff.comp_contDiffOn (trajectory_smooth bo sA sv)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P] in
theorem initial (A : ℝ × P → End V) (v : P → V) (p : P) : endpoint A v (0,p) = v p := by
  have eqn := equation (coeff A (0,p)) (constantPath (v p))
  have zeroOp : op (coeff A (0,p)) = 0 := by
    apply ContinuousLinearMap.ext; intro w
    change integralOp (PathComposition.applyField ((0:ℝ) • samples A (0,p)) w) = 0
    rw [zero_smul]
    have nil : PathComposition.applyField (0 : Paths (End V)) w = 0 := by
      apply ContinuousMap.ext; intro s; rfl
    rw [nil,map_zero]
  rw [zeroOp,ContinuousLinearMap.zero_apply,add_zero] at eqn
  exact congrArg (fun path : Paths V => path oneTime) eqn

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P] in
private theorem at_fraction {A : ℝ × P → End V} {T : ℝ} {B : Set P}
    (cont : ContinuousOn A (domain T B)) (v : P → V) {z : ℝ × P} (hz : z ∈ domain T B) (a : Time) :
    trajectory A v z a = endpoint A v ((a:ℝ)*z.1,z.2) := by
  have canon : (a:ℝ) • scale a (coeff A z) = coeff A ((a:ℝ)*z.1,z.2) := by
    apply ContinuousMap.ext; intro s
    change (a:ℝ) • (z.1 • samples A z (fraction a s)) =
      ((a:ℝ)*z.1) • samples A ((a:ℝ)*z.1,z.2) s
    rw [smul_smul,samples_apply cont hz,samples_apply cont (segment_mem hz a)]
    change ((a:ℝ)*z.1) • A (((s:ℝ)*a)*z.1,z.2) = ((a:ℝ)*z.1) • A ((s:ℝ)*(a*z.1),z.2)
    rw [mul_assoc]
  have eqn := solution_scale a (coeff A z) (v z.2)
  rw [canon] at eqn
  have one : fraction a oneTime = a := Subtype.ext (by change (1:ℝ)*a = a; rw [one_mul])
  have val := congrArg (fun path : Paths V => path oneTime) eqn
  change trajectory A v z (fraction a oneTime) = endpoint A v ((a:ℝ)*z.1,z.2) at val
  rwa [one] at val

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P] in
theorem integral_identity {A : ℝ × P → End V} {T : ℝ} {B : Set P}
    (cont : ContinuousOn A (domain T B)) (v : P → V) {z : ℝ × P} (hz : z ∈ domain T B) :
    endpoint A v z = v z.2 + RayPrimitive.primitive (fun q => A q (endpoint A v q)) z := by
  let U := trajectory A v z
  let g (t : ℝ) := A (t,z.2) (endpoint A v (t,z.2))
  have eqn := congrArg (fun path : Paths V => path oneTime) (equation (coeff A z) (constantPath (v z.2)))
  change endpoint A v z = v z.2 + ∫ s in (0:ℝ)..1, extend (PathComposition.applyField (coeff A z) U) s at eqn
  rw [eqn]
  congr 1
  change (∫ s in (0:ℝ)..1, extend (PathComposition.applyField (coeff A z) U) s) = ∫ t in (0:ℝ)..z.1, g t
  have span : (∫ s in (0:ℝ)..1, extend (PathComposition.applyField (coeff A z) U) s) =
      ∫ s in (0:ℝ)..1, z.1 • g (s*z.1) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have ok : s ∈ Icc (0:ℝ) 1 := by simpa using hs
    unfold extend
    rw [projIcc_of_mem zero_le_one ok]
    let a : Time := ⟨s,ok⟩
    change z.1 • ((samples A z a) (trajectory A v z a)) = _
    rw [samples_apply cont hz,at_fraction cont v hz a]
  rw [span,intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_right]
  simp

theorem evolves {A : ℝ × P → End V} {v : P → V} {T : ℝ} {B : Set P} (bo : IsOpen B)
    (sA : ContDiffOn ℝ ∞ A (domain T B)) (sv : ContDiffOn ℝ ∞ v B)
    {z : ℝ × P} (hz : z ∈ domain T B) :
    HasDerivAt (fun t => endpoint A v (t,z.2)) (A z (endpoint A v z)) z.1 := by
  let g (q : ℝ × P) := A q (endpoint A v q)
  have sg : ContDiffOn ℝ ∞ g (domain T B) := sA.clm_apply (smooth bo sA sv)
  have dp := (RayPrimitive.time_derivative bo sg hz).const_add (v z.2)
  apply dp.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hz.1] with t ht
  exact integral_identity sA.continuousOn v (z := (t,z.2)) ⟨ht,hz.2⟩

end
end Conformal49.LinearFlowStrip
