import Schlafli.PhysicalBallInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Schlafli.PeriodicBallChart
open Set PhysicalGalerkin GlobalPeriodicInput ParameterVariation RealCauchyRightInverse TorusCauchyRightInverse
open scoped ContDiff Topology
noncomputable section

/-- A smooth clip that equals the identity on [-1/4,1/4] and whose image stays
inside the compact regular part of arcsine. -/
def clip (x : ℝ) := x*Real.smoothTransition (2-8*x^2)
private theorem clip_smooth : ContDiff ℝ ∞ clip :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))
private theorem clip_range (x : ℝ) : |clip x|≤1/2 := by
  by_cases h : 1/2≤|x|
  · have u : 2-8*x^2 ≤ 0 := by nlinarith [sq_abs x,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) h]
    simp only [clip,Real.smoothTransition.zero_of_nonpos u,mul_zero,abs_zero]; norm_num
  · rw [clip,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg _)).trans_eq (mul_one _) |>.trans (le_of_not_ge h)
private theorem clip_id {x : ℝ} (h : |x|≤1/4) : clip x=x := by
  have e : 1≤2-8*x^2 := by nlinarith [mul_self_le_mul_self (abs_nonneg x) h,sq_abs x]
  simp [clip,Real.smoothTransition.one_of_one_le e]

def localCoordinate (r : ℝ) :=
  Real.arcsin (clip (Real.sin (2*Real.pi*(r-1/2)))) / (2*Real.pi)

theorem coord_smooth : ContDiff ℝ ∞ localCoordinate := by
  let g := fun r : ℝ => clip (Real.sin (2*Real.pi*(r-1/2)))
  have h : ContDiff ℝ ∞ g := clip_smooth.comp (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have m : ContDiff ℝ ∞ (fun r => Real.arcsin (g r)) := by
    apply contDiff_iff_contDiffAt.mpr; intro x
    have bd := abs_le.mp (clip_range (Real.sin (2*Real.pi*(x-1/2))))
    change -_≤g x ∧ g x≤_ at bd
    exact (Real.contDiffAt_arcsin (by linarith : g x≠ -1) (by linarith : g x ≠ 1)).comp x h.contDiffAt
  exact m.div_const _

theorem periodic : Function.Periodic localCoordinate 1 := by
  intro x
  simp only [localCoordinate]
  rw [show 2*Real.pi*((x+1)-1/2)=2*Real.pi*(x-1/2)+2*Real.pi by ring,Real.sin_periodic _]

theorem coord_exact (r : ℝ) (h : |r-1/2| ≤ 1/32) : localCoordinate r = r-1/2 := by
  have hp := Real.pi_pos
  have hπ := Real.pi_lt_four
  have w : |2*Real.pi*(r-1/2)|≤1/4 := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0≤2*Real.pi)]
  have range := abs_le.mp w
  have big := Real.pi_gt_three
  rw [localCoordinate,clip_id (Real.abs_sin_le_abs.trans w),Real.arcsin_sin (by linarith) (by linarith)]
  field_simp
  ring

/-- Inverse of (x₀+x₁+x₂,x₀−x₂,x₁−x₂), before the fixed chart translation. -/
def affineInverse (p : P) : T :=
  ![(p.1+2*p.2.1-p.2.2)/3,(p.1-p.2.1+2*p.2.2)/3,(p.1-p.2.1-p.2.2)/3]

private theorem affine_smooth : ContDiff ℝ ∞ affineInverse := by
  have h0 : ContDiff ℝ ∞ (fun p : P => p.1) := contDiff_fst
  have h1 : ContDiff ℝ ∞ (fun p : P => p.2.1) := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : P => p.2.2) := contDiff_snd.comp contDiff_snd
  apply contDiff_pi.mpr; intro i; fin_cases i
  · exact ((h0.add (contDiff_const.mul h1)).sub h2).div_const 3
  · exact ((h0.sub h1).add (contDiff_const.mul h2)).div_const 3
  · exact ((h0.sub h1).sub h2).div_const 3

theorem affine_left (x : T) : affineInverse (observation x)=x := by
  ext i; fin_cases i <;> change (_ : ℝ)=_ <;>
    first
    | change ((x 0+x 1+x 2)+2*(x 0-x 2)-(x 1-x 2))/3=x 0; ring
    | change ((x 0+x 1+x 2)-(x 0-x 2)+2*(x 1-x 2))/3=x 1; ring
    | change ((x 0+x 1+x 2)-(x 0-x 2)-(x 1-x 2))/3=x 2; ring

def physical (v : GlobalPeriodicInput.R) : T :=
  affineInverse (localCoordinate v.1,periodic.lift (v.2 0),periodic.lift (v.2 1))

theorem physical_smooth : ContDiff ℝ ∞ (fun p : P => physical (chart p)) := by
  have e (p : P) : physical (chart p)=affineInverse
      (localCoordinate p.1,localCoordinate p.2.1,localCoordinate p.2.2) := by
    change affineInverse (_,periodic.lift (p.2.1:UnitAddCircle),periodic.lift (p.2.2:UnitAddCircle))=_
    rw [Function.Periodic.lift_coe,Function.Periodic.lift_coe]
    rfl
  simp_rw [e]
  exact affine_smooth.comp ((coord_smooth.comp contDiff_fst).prodMk
    ((coord_smooth.comp (contDiff_fst.comp contDiff_snd)).prodMk (coord_smooth.comp (contDiff_snd.comp contDiff_snd))))

theorem on_ball {r : ℝ} (hr : r≤1/100) (x : T) (hx : x∈Metric.ball 0 r) :
    physical (chart (observation x+TorusCauchyRightInverse.center))=x := by
  obtain ⟨t,y,z⟩ := observation_ball hx
  let p := observation x
  have et : localCoordinate (p.1+1/2)=p.1 := by
    rw [coord_exact _ (by rw [add_sub_cancel_right]; linarith)]; ring
  have ey : localCoordinate (p.2.1+1/2)=p.2.1 := by
    rw [coord_exact _ (by rw [add_sub_cancel_right]; linarith)]; ring
  have ez : localCoordinate (p.2.2+1/2)=p.2.2 := by
    rw [coord_exact _ (by rw [add_sub_cancel_right]; linarith)]; ring
  change affineInverse (localCoordinate (p.1+1/2),periodic.lift ((p.2.1+1/2:ℝ):UnitAddCircle),
      periodic.lift ((p.2.2+1/2:ℝ):UnitAddCircle))=x
  rw [Function.Periodic.lift_coe,Function.Periodic.lift_coe,et,ey,ez]
  exact affine_left x

theorem global_coordinate_bound (t : ℝ) : |localCoordinate t|≤1/4 := by
  rw [localCoordinate,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),div_le_iff₀ (by positivity)]
  have h := Real.arcsin_mem_Icc (clip (Real.sin (2*Real.pi*(t-1/2))))
  apply abs_le.mpr
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem global_physical_bound (p : GlobalPeriodicInput.R) : ‖physical p‖≤1/3 := by
  have circ (x : UnitAddCircle) : |periodic.lift x|≤1/4 := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x; exact global_coordinate_bound r
  have a := abs_le.mp (global_coordinate_bound p.1)
  have b := abs_le.mp (circ (p.2 0))
  have c := abs_le.mp (circ (p.2 1))
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/3)).mpr
  intro i; rw [Real.norm_eq_abs]; apply abs_le.mpr; fin_cases i <;> dsimp [physical,affineInverse] <;> constructor <;> linarith

#print axioms global_physical_bound
#print axioms physical_smooth
#print axioms on_ball
end
end Schlafli.PeriodicBallChart