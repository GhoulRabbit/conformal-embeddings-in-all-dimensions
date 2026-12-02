import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace Schlafli.ThreeSymbol

/-- Rows of the first-order symbol obtained from the three symmetric annihilators. -/
def pencil (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2*x, z-y, y-z; z-x, 2*y, x-z; y-x, x-y, 2*z]

def lengthSq (u v : ℝ) : ℝ := u^2+v^2+(-u-v)^2
def product (u v : ℝ) : ℝ := u*v*(-u-v)

theorem determinant (t u v : ℝ) :
    (pencil (t+u) (t+v) (t-u-v)).det =
      8*t^3-7*lengthSq u v*t-10*product u v := by
  rw [Matrix.det_fin_three]
  change (2*(t+u))*(2*(t+v))*(2*(t-u-v)) -
    (2*(t+u))*((t+u)-(t-u-v))*((t+u)-(t+v)) -
    ((t-u-v)-(t+v))*((t-u-v)-(t+u))*(2*(t-u-v)) +
    ((t-u-v)-(t+v))*((t+u)-(t-u-v))*((t+v)-(t+u)) +
    ((t+v)-(t-u-v))*((t-u-v)-(t+u))*((t+u)-(t+v)) -
    ((t+v)-(t-u-v))*(2*(t+v))*((t+v)-(t+u)) = _
  unfold lengthSq product
  ring

theorem product_bound (u v : ℝ) :
    54*(product u v)^2 ≤ (lengthSq u v)^3 := by
  have id : (lengthSq u v)^3 - 54*(product u v)^2 =
      2*((u-v)*(v-(-u-v))*((-u-v)-u))^2 := by unfold lengthSq product; ring
  linarith [sq_nonneg ((u-v)*(v-(-u-v))*((-u-v)-u))]

/-- A uniform separation from the cubic discriminant locus on transverse unit directions. -/
theorem discriminant_bound (u v : ℝ) :
    7776*(lengthSq u v)^3 ≤
      -4*8*(-7*lengthSq u v)^3-27*8^2*(-10*product u v)^2 := by
  nlinarith only [product_bound u v]

theorem strictly_hyperbolic (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧
      (pencil (x+u) (x+v) (x-u-v)).det=0 ∧
      (pencil (y+u) (y+v) (y-u-v)).det=0 ∧
      (pencil (z+u) (z+v) (z-u-v)).det=0 := by
  let s := lengthSq u v
  let q := product u v
  have hs : 0 < s := by
    dsimp [s,lengthSq]
    rcases huv with h|h
    · linarith [sq_pos_of_ne_zero h, sq_nonneg v, sq_nonneg (-u-v)]
    · linarith [sq_pos_of_ne_zero h, sq_nonneg u, sq_nonneg (-u-v)]
  let a := Real.sqrt (s/6)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hsa : s = 6*a^2 := by
    have he : a^2 = s/6 := Real.sq_sqrt (by positivity)
    linarith
  have hq : q^2 ≤ (2*a^3)^2 := by
    have h : 54*q^2 ≤ s^3 := product_bound u v
    rw [hsa] at h
    nlinarith only [h]
  obtain ⟨hlo,hhi⟩ := abs_le_of_sq_le_sq' hq (by positivity)
  let f := fun t : ℝ => 8*t^3-7*s*t-10*q
  have hc : Continuous f := by dsimp [f]; fun_prop
  have ha3 : 0 < a^3 := by positivity
  have f₁ : f (-3*a) < 0 := by dsimp [f]; rw [hsa]; nlinarith only [hlo,ha3]
  have f₂ : 0 < f (-a) := by dsimp [f]; rw [hsa]; nlinarith only [hhi,ha3]
  have f₃ : f a < 0 := by dsimp [f]; rw [hsa]; nlinarith only [hlo,ha3]
  have f₄ : 0 < f (3*a) := by dsimp [f]; rw [hsa]; nlinarith only [hhi,ha3]
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo (show -3*a ≤ -a by linarith)
    hc.continuousOn (show 0 ∈ Set.Ioo (f (-3*a)) (f (-a)) from ⟨f₁,f₂⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' (show -a ≤ a by linarith)
    hc.continuousOn (show 0 ∈ Set.Ioo (f a) (f (-a)) from ⟨f₃,f₂⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo (show a ≤ 3*a by linarith)
    hc.continuousOn (show 0 ∈ Set.Ioo (f a) (f (3*a)) from ⟨f₃,f₄⟩)
  exact ⟨x,y,z,hx.2.trans hy.1,hy.2.trans hz.1,
    (determinant x u v).trans ex,(determinant y u v).trans ey,(determinant z u v).trans ez⟩

#print axioms strictly_hyperbolic
end Schlafli.ThreeSymbol
