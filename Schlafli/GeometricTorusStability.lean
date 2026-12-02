import Schlafli.JointTimeDerivative
import Schlafli.TorusEvolutionEnergy

namespace Schlafli.GeometricTorusStability
open Set MeasureTheory PhysicalGalerkin CutoffCommutator FiniteHilbertEnergy
open GeometricSymbolEnergy GeometricTimeEnergy TorusEvolutionEnergy GalerkinCoercivity FrequencyGain
open ThreeMovingPencil ThreeMovingGeometry
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Low-order estimate for the actual double-filtered system. The reference and
the constants of the symbol and its time derivative are fixed before the
window. The only separate energy estimate used is production by the principal
spatial generator applied to arbitrary trial amplitudes. -/
theorem uniform {a b : ℝ} (hab : a < b) (z : Jet) (hz : Good z) (w : Freq → Transverse)
    (hw : ∀ k, w k ∈ directions) (basis : ι → Hilbert →L[ℂ] Hilbert)
    (F Ft : ℝ → ι → Direction → ℝ → ℝ → ℂ) (C T : ι → ℝ) (hc : ∀ i, 0 ≤ C i)
    (htn : ∀ i, 0 ≤ T i) (small : (∑ i, C i*‖basis i‖)*radius4 ≤ 81/1600)
    (cont : ∀ t i k, Continuous (F t i (w k)).uncurry)
    (reg : ∀ t ∈ Icc a b, ∀ i k, PeriodicFour (F t i (w k)) (C i))
    (regt : ∀ t ∈ Icc a b, ∀ i k, PeriodicFour (Ft t i (w k)) (T i))
    (contFt : ∀ i k, Continuous (fun p : ℝ × (ℝ × ℝ) => Ft p.1 i (w k) p.2.1 p.2.2))
    (der : ∀ t ∈ Icc a b, ∀ i k, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => F r i (w k) x y) (Ft t i (w k) x y) (Icc a b) t)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc a b))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b))
    {H : ℝ} (hH : 0 ≤ H) :
    let S := fun r => geometricField z w basis (F r)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (W : Finset Mode) (σ : Mode → ℝ) (x₀ : State W),
      (∀ r ∈ Icc a b, ∀ v : State W, spatialRate (positions W) (S r) (blocks v)
        (blocks (velocity σ (A r) (B r) v)) ≤ H*mass (positions W) (blocks v)) →
      ∃ u : ℝ → State W, u a = x₀ ∧ ContDiffOn ℝ Order u (Icc a b) ∧
        (∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r) + force σ (f r)) (Icc a b) r) ∧
        ∀ t ∈ Icc a b, let c : ℝ := 81/1600
          let K := (H+(∑ i, T i*‖basis i‖)*radius4+M)/c
          c*mass (positions W) (blocks (u t)) ≤ Real.exp (K*(t-a)) * quadratic (positions W) (blocks x₀)
            (applyK (positions W) (S a) (blocks x₀)) +
            ∫ r in a..t, Real.exp (K*(t-r))*(M*mass (positions W) (blocks (force (W:=W) σ (f r)))) := by
  dsimp only
  obtain ⟨M,hM,both⟩ := uniform_fields z hz w hw basis C hc small
  refine ⟨M,hM,fun W σ x₀ principal => ?_⟩
  have timeDt (r : ℝ) (hr : r ∈ Icc a b) := field_time z w basis F (Ft r) T htn cont (regt r hr)
    (fun i k => JointTimeDerivative.square (fun t => F t i (w k)) (fun t => Ft t i (w k))
      (fun t => cont t i k) (contFt i k) (fun t ht => der t ht i k) r hr)
  exact stable hab W σ A B f ha hb hf x₀ (fun r => geometricField z w basis (F r))
    (fun r => symCell (fun d k => symbolCoeff basis (Ft r) d (w k))) (by norm_num) hM
    (mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (htn i) (norm_nonneg _)))
      (tsum_nonneg (FourierSchur.latticeWeight_nonneg 4))) hH
    (fun r hr v => (both (F r) (reg r hr) _ (blocks v)).1)
    (fun r hr v => (both (F r) (reg r hr) _ v).2)
    (fun r hr v => (timeDt r hr).2 _ (blocks v)) principal (fun r hr m _ k _ => (timeDt r hr).1 m k)

#print axioms uniform
end
end Schlafli.GeometricTorusStability