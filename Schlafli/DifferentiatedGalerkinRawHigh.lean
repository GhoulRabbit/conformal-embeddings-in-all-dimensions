import Schlafli.DifferentiatedGalerkinSampleData
import Schlafli.DifferentiatedGalerkinNewtonScales
import Schlafli.ChosenComponentNorm

namespace Schlafli.DifferentiatedGalerkinRawHigh
open Set ParameterVariation NewtonStageCoefficientGrowth ChosenStageSolver ChosenComponentNorm
open SeedFourierBallInverse NewtonTorusSmoothing NewtonFourierTail ConcreteNewtonStage
open MovingMetricIdentity NewtonSourceProducts
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

/-- For the actual raw correction, the high estimate has exactly one preceding-scale
power per derivative. The fixed additional loss is the coarse error loss plus six,
independent of the requested Sobolev order or of any choice of solution. -/
theorem actual :
    ∃ η : ℝ,0<η ∧ ∀ {I : Type*} (σ : I→Sample η) (prev s : I→ℝ), (∀ i,(σ i).scale=prev i) →
    ∀ (S : I→State) (g : I→ConcreteNewtonStage.Data),
    (∀ i,(σ i).Z=fun x => (actualJet (s i) (S i).1 (S i).2.1 x,(S i).2.2 x)) →
    (∀ i,ContDiff ℝ ∞ (S i).1) → (∀ i,ContDiff ℝ ∞ (S i).2.1) → (∀ i,ContDiff ℝ ∞ (S i).2.2) →
    ∀ {M G H : ℝ}, 0≤M → (∀ i,Issued M G H (s i) (S i) (g i)) →
    (∀ i p q j,Summable (mass j (coeff (SeeleyNewtonTorus.extendData (g i) p q)))) →
    ∀ loss : ℕ,(∀ j,∃ A : ℝ,0≤A ∧ ∀ i p q,
      normAt (3+j) (SeeleyNewtonTorus.extendData (g i) p q)≤A*(prev i)^(j+loss)) →
    ∀ k, ∃ B : ℝ,0≤B ∧ ∀ i q,normAt k (rawComponent (solve M G H (s i) (S i) (g i)) q) ≤ B*(prev i)^(k+loss+6) := by
  obtain ⟨η,ep,assemble⟩ := DifferentiatedGalerkinSampleData.inputs
  refine ⟨η,ep,?_⟩
  intro I σ prev s sec S g repr su sv sw M G H hm go reg loss coarse k
  have hp (i : I) : 1≤prev i := (sec i) ▸ (σ i).ht (σ i).n
  let h := fun i => (prev i)^loss
  have hn i : 0≤h i := pow_nonneg (zero_le_one.trans (hp i)) _
  have raw (l : ℕ) (p q : Fin 3) : Bounds prev h (Metric.ball (0:T) 1) (l+3) (fun i x => residual (g i) x p q) :=
    DifferentiatedGalerkinNewtonScales.previous prev (fun i => SeeleyNewtonTorus.extendData (g i) p q) loss hp
      (fun i j => reg i p q j)
      (fun j => by obtain ⟨A,an,b⟩ := coarse j; exact ⟨A,an,fun i => b i p q⟩) _ _
  obtain ⟨B,bn,bd⟩ := ChosenComponentNorm.of_jets prev h hp hn s S g go k 3 (by
    intro l _
    obtain ⟨K,X,Y,C,D,kn,xn,yn,cn,dn,data⟩ := assemble σ prev h (fun i => (sec i).le) hn s
      (fun i => (S i).1) (fun i => (S i).2.1) (fun i => (S i).2.2) (fun i => residual (g i)) repr
      (R:=1/100) (by norm_num) (fun i => (su i).contDiffOn) (fun i => (sv i).contDiffOn) (fun i => (sw i).contDiffOn) l (raw l)
    obtain ⟨V,vn,step⟩ := DifferentiatedGalerkinSeparated.amplified (fun i => (selected (go i)).val) hp hn hm
      (by norm_num : (1:ℝ)/100≤1/6) kn xn yn cn dn data
    exact ⟨V,vn,fun n q x hx => by
      have u := step n q x (contains_box (by norm_num : (1:ℝ)/128<1/100) hx)
      simpa only [Nat.add_zero,Nat.add_assoc] using u⟩)
  refine ⟨B,bn,fun i q => (bd i q).trans_eq ?_⟩
  dsimp only [h]
  rw [show k+loss+6=(k+3+3)+loss by omega,pow_add];ring

#print axioms actual
end
end Schlafli.DifferentiatedGalerkinRawHigh
