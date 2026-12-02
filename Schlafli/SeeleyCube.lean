import Schlafli.SeeleyInterval

namespace Schlafli.SeeleyCube
open SeeleyInterval Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev P := Fin 3 → ℝ
def unitCube : Set P := {x | ∀ i, x i ∈ Icc 0 1}

/-- Tensor product of the same one-dimensional extension in all three
coordinates of the Newton chart. -/
def cube (f : P → E) (x : P) : E :=
  interval (fun a => interval (fun b => interval
    (fun c => f ![a,b,c]) (x 2)) (x 1)) (x 0)

theorem cube_eqOn (f : P → E) : EqOn (cube f) f unitCube := by
  intro x hx
  rw [cube,eqOn_interval _ _ (hx 0),eqOn_interval _ _ (hx 1),eqOn_interval _ _ (hx 2)]
  congr 1; funext i; fin_cases i <;> rfl

theorem cube_dependsOnly {f g : P → E} (h : EqOn f g unitCube) : cube f = cube g := by
  funext x
  unfold cube
  apply congrFun _ (x 0); apply dependsOnly; intro a ha
  apply congrFun _ (x 1); apply dependsOnly; intro b hb
  apply congrFun _ (x 2); apply dependsOnly; intro c hc
  apply h; intro i; fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem intervalZero : interval (fun _ => (0:E)) = 0 := by
  funext x; simp [interval,SeeleyExtension.extend,SeeleyExtension.reflected,SeeleyExtension.row]

theorem cube_vanishes (f : P → E) (x : P) (hx : ∃ i, x i ≤ -1 ∨ 2 ≤ x i) :
    cube f x = 0 := by
  obtain ⟨i,hi⟩ := hx
  fin_cases i
  · exact vanishes _ hi
  · unfold cube
    have z (a : ℝ) : interval (fun b => interval (fun c => f ![a,b,c]) (x 2)) (x 1) = 0 :=
      vanishes _ hi
    simp only [z,intervalZero,Pi.zero_apply]
  · unfold cube
    have z (a b : ℝ) : interval (fun c => f ![a,b,c]) (x 2) = 0 := vanishes _ hi
    simp only [z,intervalZero,Pi.zero_apply]

#print axioms cube_eqOn
#print axioms cube_dependsOnly
#print axioms cube_vanishes
end
end Schlafli.SeeleyCube
