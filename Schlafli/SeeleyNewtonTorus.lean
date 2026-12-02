import Schlafli.SeeleyCubeContinuous
import Schlafli.NewtonPhysicalBounds

namespace Schlafli.SeeleyNewtonTorus
open Set SeeleyCube NewtonTorusSmoothing
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

def window (x : ℝ) : ℝ := Real.smoothTransition (8*x+3) * Real.smoothTransition (3-8*x)

theorem continuous_window : Continuous window := by
  exact (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id)))

theorem window_eq_one (x : ℝ) (h : x ∈ Icc (-(1:ℝ)/4) (1/4)) : window x = 1 := by
  have a:=h.1; have b:=h.2
  simp [window,Real.smoothTransition.one_of_one_le (show 1 ≤ 8*x+3 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 3-8*x by linarith)]

theorem window_eq_zero (x : ℝ) (h : x ≤ -3/8 ∨ 3/8 ≤ x) : window x = 0 := by
  rcases h with a | b
  · simp [window,Real.smoothTransition.zero_of_nonpos (show 8*x+3 ≤ 0 by linarith)]
  · simp [window,Real.smoothTransition.zero_of_nonpos (show 3-8*x ≤ 0 by linarith)]

def gate := AddCircle.liftIco (1:ℝ) (-1/2) window
def wide (x : ℝ) : ℝ := Real.smoothTransition (8*x+4) * Real.smoothTransition (4-8*x)
def coordinate := AddCircle.liftIco (1:ℝ) (-1/2) (fun u => wide u*u)

theorem continuous_wide : Continuous wide :=
  (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id)))

theorem wide_one (x : ℝ) (h : x ∈ Icc (-(3:ℝ)/8) (3/8)) : wide x = 1 := by
  have a:=h.1; have b:=h.2
  simp [wide,Real.smoothTransition.one_of_one_le (show 1 ≤ 8*x+4 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 4-8*x by linarith)]

theorem wide_zero (x : ℝ) (h : x ≤ -1/2 ∨ 1/2 ≤ x) : wide x = 0 := by
  rcases h with a | b
  · simp [wide,Real.smoothTransition.zero_of_nonpos (show 8*x+4 ≤ 0 by linarith)]
  · simp [wide,Real.smoothTransition.zero_of_nonpos (show 4-8*x ≤ 0 by linarith)]

theorem continuous_gate : Continuous gate := by
  apply AddCircle.liftIco_continuous _ continuous_window.continuousOn
  rw [window_eq_zero _ (Or.inl (by norm_num)),window_eq_zero _ (Or.inr (by norm_num))]

theorem continuous_coordinate : Continuous coordinate := by
  apply AddCircle.liftIco_continuous _ (continuous_wide.mul continuous_id).continuousOn
  simp only [wide_zero _ (Or.inl (by norm_num : -(1:ℝ)/2 ≤ -1/2)),
    wide_zero _ (Or.inr (by norm_num : (1:ℝ)/2 ≤ -1/2+1)),zero_mul]

def domain : Set P := {x | ∀ i, x i ∈ Icc (-(1:ℝ)/128) (1/128)}
def chart (y : P) : P := fun i => (y i-1/2)/64
def invChart (z : Torus) : P := fun i => 64*coordinate (z i)+1/2

/-- A single compactly supported periodization of the tensor extension
with a fixed interior Newton chart at the origin. -/
def periodize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P → E) (z : Torus) : E :=
  (∏ i : Fin 3, gate (z i)) • cube (f ∘ chart) (invChart z)

theorem continuous_periodize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P → E) (hf : Continuous f) : Continuous (periodize f) := by
  have a : Continuous chart := continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _
  have b : Continuous invChart := continuous_pi fun i =>
    (continuous_const.mul (continuous_coordinate.comp (continuous_apply i))).add continuous_const
  exact (continuous_finset_prod _ (fun i _ => continuous_gate.comp (continuous_apply i))).smul
    ((continuous_cube _ (hf.comp a)).comp b)

theorem agreement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P → E) {x : P} (hx : x ∈ domain) : periodize f (NewtonPhysicalBounds.descend x) = f x := by
  have small (i : Fin 3) := hx i
  have narrow (i : Fin 3) : x i ∈ Icc (-(1:ℝ)/4) (1/4) :=
    ⟨le_trans (by norm_num) (small i).1, le_trans (small i).2 (by norm_num)⟩
  have ic (i : Fin 3) : x i ∈ Ico (-(1:ℝ)/2) (-1/2+1) :=
    ⟨le_trans (by norm_num) (small i).1,lt_of_le_of_lt (small i).2 (by norm_num)⟩
  have g (i : Fin 3) : gate (NewtonPhysicalBounds.descend x i) = 1 :=
    (AddCircle.liftIco_coe_apply (f:=window) (ic i)).trans (window_eq_one _ (narrow i))
  have c (i : Fin 3) : coordinate (NewtonPhysicalBounds.descend x i) = x i := by
    change AddCircle.liftIco (1:ℝ) (-1/2) (fun u=>wide u*u) (x i) = x i
    rw [AddCircle.liftIco_coe_apply (ic i),wide_one _ ⟨le_trans (by norm_num) (small i).1,
      le_trans (small i).2 (by norm_num)⟩,one_mul]
  have m : invChart (NewtonPhysicalBounds.descend x) ∈ unitCube := by
    intro i; unfold invChart; rw [c]
    have a := (small i).1; have b := (small i).2; constructor <;> linarith
  rw [periodize,Finset.prod_eq_one (fun i _ => g i),one_smul,cube_eqOn _ m]
  apply congrArg f; funext i; unfold chart invChart; rw [c]; ring

def field (f : P → ℂ) (hf : Continuous f) : Field := ⟨periodize f,continuous_periodize f hf⟩

theorem local_field (f : P → ℂ) (hf : Continuous f) :
    EqOn ((field f hf) ∘ NewtonPhysicalBounds.descend) f domain :=
  fun _ hx => agreement f hx

#print axioms continuous_periodize
#print axioms local_field
end
end Schlafli.SeeleyNewtonTorus
