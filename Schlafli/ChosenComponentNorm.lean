import Schlafli.ChosenStageSolver
import Schlafli.ConcreteNewtonStageHighTail
import Schlafli.SeeleyFrechetSup

namespace Schlafli.ChosenComponentNorm
open Set ParameterVariation ConcreteNewtonStage ThreeMovingPencil ChosenStageSolver
open NewtonFourierTail NewtonTorusSmoothing SeeleyNewtonTorus
open scoped ContDiff
noncomputable section

def selected {M G H s : ℝ} {S : State} {g : Data} (go : Issued M G H s S g) :
    Candidate M G H s S g := Classical.choose go

theorem selected_eq {M G H s : ℝ} {S : State} {g : Data} (go : Issued M G H s S g) :
    solve M G H s S g = ChosenRawUpdate.raw (selected go).val := Classical.choose_spec go

def six : Component → Six
  | .inl i => .inl i
  | .inr (.inl i) => .inr i.castSucc
  | .inr (.inr _) => .inr 2

theorem selected_component {M G H s : ℝ} {S : State} {g : Data}
    (go : Issued M G H s S g) (q : Component) :
    rawComponent (solve M G H s S g) q =
      ChosenRawUpdate.extendOne (ChosenRawUpdate.component (selected go).val (six q)) := by
  rw [selected_eq go]; rcases q with (i|i|i) <;> rfl

/-- The stage selector is fixed before choosing any differential order.
The order sum is finite and uniform in the stage and all six components. -/
theorem of_jets {I : Type*} (T₀ h : I → ℝ) (ht : ∀ n,1≤T₀ n) (hh : ∀ n,0≤h n)
    {M G H : ℝ} (s : I → ℝ) (S : I → State) (g : I → Data)
    (go : ∀ n, Issued M G H (s n) (S n) (g n)) (k a : ℕ)
    (jets : ∀ l, l≤k → ∃ B : ℝ, 0≤B ∧ ∀ n q x, x∈domain →
      ActualReconstructionBounds.jet l (ChosenRawUpdate.component (selected (go n)).val q) x ≤
        B*(T₀ n)^(l+a+3)*h n) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q, normAt k (rawComponent (solve M G H (s n) (S n) (g n)) q) ≤
        B*(T₀ n)^(k+a+3)*h n := by
  classical
  choose C hc bound using fun l : Fin (k+1) => jets l (by omega)
  let A := ∑ l, C l
  have ha : 0≤A := Finset.sum_nonneg (fun l _ => hc l)
  obtain ⟨F,hF,ext⟩ := fixedDataFrechetSup k
  refine ⟨F*A,mul_nonneg hF ha,fun n q => ?_⟩
  rw [selected_component (go n) q]
  let f := ChosenRawUpdate.component (selected (go n)).val (six q)
  have tn := (zero_le_one.trans (ht n))
  have point (l : ℕ) (hl : l≤k) (x) (hx : x∈domain) :
      ‖iteratedFDeriv ℝ l f x‖ ≤ A*(T₀ n)^(k+a+3)*h n := by
    let i : Fin (k+1) := ⟨l,by omega⟩
    have ci : C i ≤ A := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
    exact (bound i n (six q) x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ci (pow_le_pow_right₀ (ht n) (by dsimp [i]; omega))
        (pow_nonneg tn _) ha) (hh n))
  have p := ext (fun _ _ => f) 0 0 (A*(T₀ n)^(k+a+3)*h n)
    (mul_nonneg (mul_nonneg ha (pow_nonneg tn _)) (hh n))
    ((selected (go n)).property (six q)) point
  exact p.trans_eq (by ring)

#print axioms of_jets
end
end Schlafli.ChosenComponentNorm
