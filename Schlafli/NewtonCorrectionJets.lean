import Schlafli.NewtonCorrectionFrequencies
import Schlafli.PhysicalNewtonResidual
import Schlafli.ConcreteNewtonStageHighTail

namespace Schlafli.NewtonCorrectionJets
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds NewtonPointwise ConcreteNewtonStage
open PhysicalNewtonResidual
noncomputable section

private theorem components (k : ℕ) (z : State) (hz : Regular z) (M : ℝ)
    (data : ∀ j ≤ k+1, ∀ (q : Component) x, ‖iteratedFDeriv ℝ j (component z q) x‖ ≤ M) :
    ∀ x, boundedState k x z hz (jetFactor k*M) := by
  intro x
  exact bounded_of_components k x z hz M
    (fun j hj => data j (by omega) (.inr (.inr ())) x)
    (fun j hj i => data (j+1) (by omega) (.inl i) x)
    (fun j hj i => data (j+1) (by omega) (.inr (.inl i)) x)

private theorem tail_entry (t : ℝ) (v : Raw) (q : Component) :
    component (full (tail t v)) q =
    NewtonFullField.liftedReal (rawComponent v q-smooth t (rawComponent v q)) := by
  cases q with
  | inl i => rfl
  | inr i => cases i <;> rfl

private theorem cut_entry (t : ℝ) (v : Raw) (q : Component) :
    component (update t v) q = realLift t (rawComponent v q) := by
  cases q with
  | inl i => rfl
  | inr i => cases i <;> rfl

/-- A uniform size of the actual discarded physical state, in the jet gauge
used by the pointwise quadratic expansion. -/
theorem discarded {I : Type*} (t p : I → ℝ) (v : I → Raw) (a k m : ℕ)
    (ht : ∀ i,1 ≤ t i) (hp : ∀ i,0 ≤ p i) (adj : ∀ i,(t i)^2=(p i)^3)
    (reg : ∀ i q j, Summable (mass j (coeff (rawComponent (v i) q))))
    (high : ∀ j, ∃ C : ℝ,0 ≤ C ∧ ∀ i q,normAt j (rawComponent (v i) q) ≤ C*(p i)^(j+a)) :
    ∃ K : ℝ,0 ≤ K ∧ ∀ i (hz : Regular (full (tail (t i) (v i)))) x,
      boundedState k x (full (tail (t i) (v i))) hz (K/(t i)^m) := by
  let f := fun iq : I × Component => rawComponent (v iq.1) iq.2
  have h j := NewtonCorrectionFrequencies.discarded (fun iq : I × Component => t iq.1)
    (fun iq => p iq.1) f a (fun iq => ht iq.1) (fun iq => hp iq.1) (fun iq => adj iq.1)
    (fun iq => reg iq.1 iq.2) (fun j => by
      obtain ⟨C,hC,b⟩ := high j
      exact ⟨C,hC,fun iq => b iq.1 iq.2⟩) j m
  choose A hA bound using h
  let C := ∑ j ∈ Finset.range (k+2), A j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hA j)
  have jf : 0 ≤ jetFactor k := mul_nonneg (zero_le_one.trans (NewtonPointJetGauge.positive k)) (by positivity)
  refine ⟨jetFactor k*C,mul_nonneg jf hC,fun i hz x => ?_⟩
  rw [mul_div_assoc]
  apply components
  intro j hj q y
  rw [tail_entry]
  exact (bound j (i,q) y).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun z _ => hA z) (Finset.mem_range.mpr (by omega : j<k+2)))
    (pow_nonneg (zero_le_one.trans (ht i)) _))

#print axioms discarded
end
end Schlafli.NewtonCorrectionJets
