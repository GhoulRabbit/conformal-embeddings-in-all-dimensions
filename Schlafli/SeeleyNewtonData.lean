import Schlafli.SeeleyNewtonTorus
import Schlafli.ConcreteNewtonStageDriver

namespace Schlafli.SeeleyNewtonTorus
open Set SeeleyCube NewtonTorusSmoothing
noncomputable section

def core := Metric.ball (0:P) (1/128:ℝ)

theorem core_subset : core ⊆ domain := by
  intro x hx i
  have a : ‖x‖ < (1:ℝ)/128 := by simpa [core,Metric.mem_ball,dist_zero_right] using hx
  have c := (norm_le_pi_norm x i).trans_lt a
  exact ⟨by linarith [(abs_lt.mp c).1],(abs_lt.mp c).2.le⟩

theorem core_properties : IsOpen core ∧ Convex ℝ core ∧ (0:P) ∈ core :=
  ⟨Metric.isOpen_ball,convex_ball _ _,Metric.mem_ball_self (by norm_num)⟩

def restrictBox (x : P) : P := fun i => max (-1/128) (min (1/128) (x i))

theorem restrict_mem (x : P) : restrictBox x ∈ domain :=
  fun i => ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem restrict_eq {x : P} (h : x ∈ domain) : restrictBox x = x := by
  funext i; unfold restrictBox; rw [min_eq_right (h i).2,max_eq_right (h i).1]

theorem restrictContinuous : Continuous restrictBox :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem periodize_dependsOnly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : P → E} (h : EqOn f g domain) : periodize f = periodize g := by
  have eq : cube (f ∘ chart) = cube (g ∘ chart) := by
    apply cube_dependsOnly; intro x hx; apply h; intro i
    have a := (hx i).1; have b := (hx i).2
    change -(1:ℝ)/128 ≤ (x i-1/2)/64 ∧ (x i-1/2)/64 ≤ 1/128
    constructor <;> linarith
  funext z; simp only [periodize,eq]

def completed (f : P → ℝ) (h : ContinuousOn f domain) : Field :=
  field (fun x => (f (restrictBox x) : ℂ))
    (Complex.continuous_ofReal.comp (h.comp_continuous restrictContinuous restrict_mem))

theorem completed_eq (f : P → ℝ) (h : ContinuousOn f domain) :
    ⇑(completed f h) = periodize (fun x => (f x : ℂ)) :=
  periodize_dependsOnly (fun x hx => by rw [restrict_eq hx])

/-- Actual total argument type expected by the concrete Newton driver. -/
def extendData (v : ConcreteNewtonStage.Data) (i k : Fin 3) : Field := by
  classical
  exact if h : ContinuousOn (v i k) domain then completed (v i k) h else 0

theorem extendData_agrees (v : ConcreteNewtonStage.Data)
    (h : ∀ i k, ContinuousOn (v i k) domain) (x : P) (hx : x ∈ core) (i k : Fin 3) :
    (extendData v i k (NewtonPhysicalBounds.descend x)).re = v i k x := by
  classical
  have q := core_subset hx
  simp only [extendData,dif_pos (h i k),completed,field,ContinuousMap.coe_mk]
  rw [agreement _ q,restrict_eq q,Complex.ofReal_re]

#print axioms extendData_agrees
end
end Schlafli.SeeleyNewtonTorus
