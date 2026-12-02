import Schlafli.FourDimSeed
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! An explicit conformally flat background realizing the Gauss tensor of the
five-normal seed at the origin.  Prescribing curvature away from the center
is unnecessary for this part of the Cauchy construction. -/
namespace Conformal49.ConformalBackground

open Set Schlafli Schlafli.RealGauss
open scoped BigOperators Topology
noncomputable section

abbrev I := Fin 4
abbrev X := I → ℝ

def scale (x : X) : ℝ :=
  1 + (3 / 4 : ℝ) * ∑ i, x i * (∑ j, metricLine i j * x j)

def metric (x : X) (i j : I) : ℝ := scale x * metricLine i j

@[simp] theorem scale_zero : scale 0 = 1 := by simp [scale]

theorem analytic_scale (x : X) : AnalyticAt ℝ scale x := by
  unfold scale
  have co (i : I) : AnalyticAt ℝ (fun y : X => y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).analyticAt x
  apply analyticAt_const.add
  apply analyticAt_const.mul
  apply Finset.analyticAt_sum
  intro i _
  apply (co i).mul
  apply Finset.analyticAt_sum
  intro j _
  exact analyticAt_const.mul (co j)

theorem positive_near : ∀ᶠ x in 𝓝 (0 : X), 0 < scale x :=
  (analytic_scale 0).continuousAt.eventually (lt_mem_nhds (by simp))

theorem conformal_identity (x : X) (hx : 0 < scale x) (i j : I) :
    (scale x)⁻¹ * metric x i j = metricLine i j := by
  rw [metric, inv_mul_cancel_left₀ hx.ne']

private theorem along (k l : I) (t s : ℝ) :
    scale (fun i => t * (if i = k then 1 else 0) + s * (if i = l then 1 else 0)) =
      1 + (3 / 4 : ℝ) *
        (t * (metricLine k k * t + metricLine k l * s) +
         s * (metricLine l k * t + metricLine l l * s)) := by
  classical
  unfold scale
  simp only [mul_ite, mul_one, mul_zero, mul_add, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Mixed coordinate derivative of the actual scalar field, obtained by
differentiating along two coordinate lines (also when both are the same line). -/
def mixed (F : X → ℝ) (k l : I) : ℝ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ =>
    F (fun i => t * (if i = k then 1 else 0) + s * (if i = l then 1 else 0))) 0) 0

private theorem symmH (k l : I) : metricLine l k = metricLine k l := by
  have h := congrFun (congrFun metricLine_posDef.isHermitian.eq k) l
  simpa [Matrix.conjTranspose_apply] using h

private theorem quadratic (A B C : ℝ) :
    deriv (fun t : ℝ => A + B * t + C * t ^ 2) 0 = B := by
  have ht := hasDerivAt_id (0 : ℝ)
  have h := ((hasDerivAt_const (0 : ℝ) A).add (ht.const_mul B)).add
    ((ht.pow 2).const_mul C)
  simpa using h.deriv

theorem first_zero (k i j : I) :
    deriv (fun t : ℝ => metric (fun a => t * (if a = k then 1 else 0)) i j) 0 = 0 := by
  have he : (fun t : ℝ => metric (fun a => t * (if a = k then 1 else 0)) i j) =
      fun t : ℝ => metricLine i j + 0 * t + (3 / 4 * metricLine k k * metricLine i j) * t ^ 2 := by
    funext t
    have h := congrArg (fun v : ℝ => v * metricLine i j) (along k k t 0)
    simp only [zero_mul, mul_zero, add_zero, metric] at h ⊢
    rw [h]
    ring
  rw [he]
  apply quadratic

theorem second_metric (i j k l : I) :
    mixed (fun x => metric x i j) k l = (3 / 2 : ℝ) * metricLine k l * metricLine i j := by
  unfold mixed metric
  have line (t : ℝ) :
      (fun s : ℝ => scale (fun i => t * (if i = k then 1 else 0) + s * (if i = l then 1 else 0)) * metricLine i j) =
      (fun s : ℝ => (1 + 3 / 4 * metricLine k k * t ^ 2) * metricLine i j +
        (3 / 2 * metricLine k l * metricLine i j * t) * s +
        (3 / 4 * metricLine l l * metricLine i j) * s ^ 2) := by
    funext s
    rw [along, symmH k l]
    ring
  simp_rw [line, quadratic]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
    (3 / 2 * metricLine k l * metricLine i j)).deriv

/-- Normal-coordinate expression for the covariant curvature tensor at zero. -/
def curvatureAtCenter (i j k l : I) : ℝ :=
  (mixed (fun x => metric x i l) j k + mixed (fun x => metric x j k) i l -
   mixed (fun x => metric x i k) j l - mixed (fun x => metric x j l) i k) / 2

theorem gauss_at_center (i j k l : I) :
    curvatureAtCenter i j k l =
      (∑ a, B a i k * B a j l) - (∑ a, B a i l * B a j k) := by
  rw [Schlafli.FourDimSeed.seedGauss]
  simp only [curvatureAtCenter, second_metric]
  ring

#print axioms gauss_at_center
end
end Conformal49.ConformalBackground

