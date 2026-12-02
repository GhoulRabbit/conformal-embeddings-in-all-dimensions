import Schlafli.FourSymbolStability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace Schlafli.FourHamiltonSpeed
open Schlafli.FourSymbolStability
open scoped Topology
noncomputable section
def dot (x v : X) := ∑ k, x k * v k
def radius (x : X) := Real.sqrt (dot x x)
def normalized (a : Coeff) (x : X) := polynomial (a,x) / (radius x)^3
def along (x v : X) (t : ℝ) : X := fun i => x i + t * v i
def velocity (a : Coeff) (x : X) : X :=
  fun i => deriv (fun t => normalized a (along x (unitVector i) t)) 0

private theorem decompose (v : X) : (∑ i : Fin 4, v i • unitVector i) = v := by
  ext j
  simp [Finset.sum_apply,unitVector,Pi.smul_apply,smul_eq_mul]

theorem radial_polynomial (a : Coeff) (x : X) (t : ℝ) :
    polynomial (a,t • x) = t^4 * polynomial (a,x) := by
  have hm : pencil a (t • x) = t • pencil a x := by
    ext i j
    simp only [pencil,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  simp [polynomial,hm,Matrix.det_smul]

private theorem along_zero (x v : X) : along x v 0 = x := by ext i; simp [along]
private theorem lineD (a : Coeff) (x v : X) :
    HasDerivAt (fun t => polynomial (a,along x v t)) (dot (gradient (a,x)) v) 0 := by
  have hl : HasDerivAt (along x v) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [along] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  have h := (polynomial_smooth.differentiable le_rfl (a,x)).hasFDerivAt
  have result := h.comp_hasDerivAt_of_eq _ ((hasDerivAt_const 0 a).prodMk hl)
    (by rw [along_zero])
  have e : (0,v) = ∑ i : Fin 4, v i • ((0,unitVector i) : Coeff × X) := by
    ext1
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using (decompose v).symm
  convert result using 1
  rw [e,map_sum]
  simp only [map_smul, smul_eq_mul, dot, gradient]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem euler (a : Coeff) (x : X) : dot (gradient (a,x)) x = 4 * polynomial (a,x) := by
  have eqn : (fun t => polynomial (a,along x x t)) =
      (fun t : ℝ => (1+t)^4 * polynomial (a,x)) := by
    funext t
    rw [← radial_polynomial]
    congr 2
    ext k
    simp [along,Pi.smul_apply,smul_eq_mul]; ring
  have h := lineD a x x
  rw [eqn] at h
  have h₂ := (((hasDerivAt_id' (0:ℝ)).const_add 1).pow 4).mul_const (polynomial (a,x))
  simpa using h.unique h₂

private theorem lineR (x v : X) (hx : dot x x = 1) :
    HasDerivAt (fun t => radius (along x v t)) (dot x v) 0 := by
  have he (i : Fin 4) : HasDerivAt (fun t : ℝ => x i + t*v i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  have h : HasDerivAt (fun t => dot (along x v t) (along x v t)) (2*dot x v) 0 := by
    unfold dot
    rw [Finset.mul_sum]
    apply HasDerivAt.sum
    intro i _
    convert (he i).mul (he i) using 1 <;> simp [along] <;> ring
  have h' := (Real.hasDerivAt_sqrt (x:=1) one_ne_zero).comp_of_eq 0 h (by rw [along_zero,hx])
  simpa [radius, Function.comp_def] using h'

theorem velocity_unit (a : Coeff) (x : X) (hx : dot x x = 1) (i : Fin 4) :
    velocity a x i = gradient (a,x) i - 3 * polynomial (a,x) * x i := by
  have hx' : radius x = 1 := by simp [radius, hx]
  have h := (lineD a x (unitVector i)).div ((lineR x (unitVector i) hx).pow 3)
    (by simp [along_zero,hx'])
  rw [show velocity a x i = _ from h.deriv]
  simp [dot,unitVector,along_zero,hx',pow_succ]
  <;> ring

private theorem gdot_unit (a : Coeff) (x : X) (hx : dot x x = 1) :
    dot (velocity a x) x = polynomial (a,x) := by
  calc
    _ = dot (gradient (a,x)) x - 3 * polynomial (a,x) * dot x x := by
      simp only [dot, velocity_unit a x hx, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by rw [euler, hx]; ring

theorem gradient_decomposition (a : Coeff) (x : X) (hx : dot x x = 1) (i : Fin 4) :
    gradient (a,x) i = velocity a x i + 3*dot (velocity a x) x * x i := by
  rw [velocity_unit a x hx, gdot_unit a x hx]; ring

theorem speed_bound (a : Coeff) (x : X) (hx : dot x x = 1) :
    radius (gradient (a,x)) ≤ 4 * radius (velocity a x) := by
  let g := velocity a x
  let b := dot g x
  have cs : b^2 ≤ dot g g := by
    calc
      _ ≤ dot g g * dot x x := by
        simpa only [b,dot,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g x
      _ = _ := by rw [hx, mul_one]
  have hh (i : Fin 4) : gradient (a,x) i = g i + 3*b*x i := gradient_decomposition a x hx i
  have expand : dot (gradient (a,x)) (gradient (a,x)) = dot g g + 15*b^2 := by
    calc
      _ = dot g g + 6*b*dot g x + 9*b^2*dot x x := by
        simp only [dot,hh, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        change (g i + 3*b*x i)*(g i + 3*b*x i) = _
        ring
      _ = _ := by rw [hx]; change _ + 6*b*b + 9*b^2*1 = _; ring
  have hd (y : X) : 0 ≤ dot y y := Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))
  have hg := Real.sq_sqrt (hd g)
  have hm := Real.sq_sqrt (hd (gradient (a,x)))
  change Real.sqrt _ ≤ 4*Real.sqrt (dot g g)
  nlinarith [Real.sqrt_nonneg (dot g g), Real.sqrt_nonneg (dot (gradient (a,x)) (gradient (a,x)))]

private theorem dot_scale (r : ℝ) (x : X) : dot (r • x) (r • x) = r^2 * dot x x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem radius_scale {r : ℝ} (hr : 0 < r) (x : X) : radius (r • x) = r*radius x := by
  simp only [radius,dot_scale,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]

theorem normalized_scale (a : Coeff) {r : ℝ} (hr : 0 < r) (x : X) :
    normalized a (r • x) = r * normalized a x := by
  unfold normalized
  rw [radial_polynomial, radius_scale hr]
  by_cases hz : radius x = 0
  · simp [hz]
  · field_simp [hr.ne',hz]; ring

theorem velocity_scale (a : Coeff) {r : ℝ} (hr : 0 < r) (x : X) (hx : dot x x = 1) :
    velocity a (r • x) = velocity a x := by
  funext i
  let v := unitVector i
  have eqn : (fun t => normalized a (along (r • x) v t)) =
      (fun t => r*normalized a (along x v (t/r))) := by
    funext t; rw [← normalized_scale a hr]
    congr 1
    ext j; simp only [along, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have hR : radius x = 1 := by simp [radius,hx]
  have h := ((lineD a x v).div ((lineR x v hx).pow 3) (by simp [along_zero,hR])).differentiableAt
  have hg : DifferentiableAt ℝ (fun t => normalized a (along x v t)) 0 := h
  have hc := (hg.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).div_const r) (by simp)).const_mul r
  change deriv (fun t => normalized a (along (r • x) v t)) 0 = _
  rw [eqn]
  convert hc.deriv using 1
  change velocity a x i = r * (velocity a x i * (1/r))
  field_simp

theorem speed_all_scales (a : Coeff) (x : X) (hx : dot x x = 1) (r : ℝ) (hr : 0 < r) :
    radius (gradient (a,x)) ≤ 4 * radius (velocity a (r • x)) := by
  rw [velocity_scale a hr x hx]
  exact speed_bound a x hx

private theorem sup_le_radius (v : X) : ‖v‖ ≤ radius v := by
  unfold radius
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply Real.le_sqrt_of_sq_le
  have h := Finset.single_le_sum (f := fun j : Fin 4 => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  convert h using 1
  simp only [Real.norm_eq_abs,pow_two, ← abs_mul, abs_of_nonneg (mul_self_nonneg (v i))]

def unitSet : Set X := {x | dot x x = 1}

theorem compact_unitSet : IsCompact unitSet := by
  apply (isCompact_closedBall (0:X) 1).of_isClosed_subset
  · apply isClosed_eq _ continuous_const
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul (continuous_apply i))
  · intro x hx
    have h : radius x = 1 := by change dot x x = 1 at hx; simp [radius,hx]
    simpa [Metric.mem_closedBall,dist_zero_right,h] using (sup_le_radius x)

/-- All characteristic speeds stay bounded away from zero on a common coefficient
neighborhood, uniformly over nonzero covectors of every length. -/
def SpeedNeighborhood (center : Coeff) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝 center, ∀ ξ : X, ξ ≠ 0 → c < radius (velocity a ξ)

theorem speed_of_sphere_bound (a : Coeff) {δ : ℝ}
    (ha : ∀ x ∈ unitSet, δ < ‖gradient (a,x)‖) {ξ : X} (hξ : ξ ≠ 0) :
    δ/4 < radius (velocity a ξ) := by
  have hr : 0 < radius ξ := lt_of_lt_of_le (norm_pos_iff.mpr hξ) (sup_le_radius ξ)
  let x : X := (radius ξ)⁻¹ • ξ
  have hsq := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_self_nonneg (ξ i)))
  have hx : dot x x = 1 := by
    change (radius ξ)^2 = dot ξ ξ at hsq
    rw [show dot x x = _ from dot_scale (radius ξ)⁻¹ ξ, ← hsq]
    field_simp
  have back : radius ξ • x = ξ := by simp [x,smul_smul,hr.ne']
  have hbound := speed_all_scales a x hx (radius ξ) hr
  rw [back] at hbound
  have hlow := (ha x hx).trans_le (sup_le_radius (gradient (a,x)))
  linarith

theorem speed_near_of_sphere {center : Coeff} {δ : ℝ} (hp : 0 < δ)
    (h : ∀ᶠ a in 𝓝 center, ∀ x ∈ unitSet, δ < ‖gradient (a,x)‖) : SpeedNeighborhood center :=
  ⟨δ/4, by positivity, h.mono fun a ha _ hξ => speed_of_sphere_bound a ha hξ⟩

theorem uniform_nonzero_speed :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝 base, ∀ ξ : X, ξ ≠ 0 → c < radius (velocity a ξ) := by
  have hn : unitSet.Nonempty := ⟨unitVector 0, by simp [unitSet,dot,unitVector]⟩
  have hz : (0:X) ∉ unitSet := by simp [unitSet,dot]
  obtain ⟨δ,hp,he⟩ := uniform_gradient compact_unitSet hn hz
  exact speed_near_of_sphere hp he

#print axioms euler
#print axioms gradient_decomposition
#print axioms speed_bound
#print axioms speed_all_scales
#print axioms uniform_nonzero_speed
end
end Schlafli.FourHamiltonSpeed
