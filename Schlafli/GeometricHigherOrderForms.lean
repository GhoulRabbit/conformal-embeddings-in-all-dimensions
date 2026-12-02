import Schlafli.ActualTorusStability
import Schlafli.DifferentiatedGalerkinClosed

namespace Schlafli.GeometricHigherOrderForms
set_option maxHeartbeats 1600000
open Set MeasureTheory GeometricSymbolEnergy TorusEvolutionEnergy PhysicalGalerkin
open ThreeMovingPencil ThreeMovingGeometry FrequencyGain FourierCoupling
open FiniteHilbertEnergy FilteredEvolution
open ActualTorusStability GeometricTimeEnergy DifferentiatedGalerkinClosed
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem geometric_forms {t₀ t₁ : ℝ} (hab : t₀ < t₁) (z : Jet) (hz : Good z) (w : Freq → Transverse)
    (hw : ∀ k, w k ∈ directions) (basis : ι → Op Hilbert)
    (F Ft : ℝ → ι → Direction → ℝ → ℝ → ℂ) (C T : ι → ℝ) (hc : ∀ i, 0 ≤ C i)
    (ht : ∀ i, 0 ≤ T i) (small : (∑ i, C i*‖basis i‖)*radius4 ≤ 81/1600)
    (cont : ∀ t i k, Continuous (F t i (w k)).uncurry)
    (reg : ∀ t ∈ Icc t₀ t₁, ∀ i k, PeriodicFour (F t i (w k)) (C i))
    (regt : ∀ t ∈ Icc t₀ t₁, ∀ i k, PeriodicFour (Ft t i (w k)) (T i))
    (contFt : ∀ i k, Continuous (fun p : ℝ × (ℝ × ℝ) => Ft p.1 i (w k) p.2.1 p.2.2))
    (der : ∀ t ∈ Icc t₀ t₁, ∀ i k, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => F r i (w k) x y) (Ft t i (w k) x y) (Icc t₀ t₁) t)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    (h : FourierControl (Icc t₀ t₁) z w basis F A B) :
    ∃ M G H : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ 0 ≤ H ∧ ∀ (W : Finset Mode) {N : ℝ}, 1 ≤ N →
      (∀ n ∉ positions W, sigma N n=0) →
      Forms (a:=t₀) (b:=t₁) W (fun t => geometricField z w basis (F t))
        (fun t => CutoffCommutator.symCell (fun d k => symbolCoeff basis (Ft t) d (w k)))
        (modeSigma N) A B (81/1600) M G H := by
  obtain ⟨M,hm,field⟩ := uniform_fields z hz w hw basis C hc small
  let R := ∑' d, FourierSchur.latticeWeight 3 d
  let G := (∑ i, T i*‖basis i‖)*radius4
  let H := h.cMass+2*(4*h.cH*R)*(h.cA*R)+M*(1+(h.cB*radius4)^2)
  have hR : 0 ≤ R := tsum_nonneg (FourierSchur.latticeWeight_nonneg 3)
  have hG : 0 ≤ G := mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (ht i) (norm_nonneg _)))
    (tsum_nonneg (FourierSchur.latticeWeight_nonneg 4))
  have hH : 0 ≤ H := by
    have := h.posH
    have := h.posA
    have := h.posMass
    dsimp only [H]
    positivity
  refine ⟨M,G,H,hm,hG,hH,?_⟩
  intro W N hn out
  have derivative (r : ℝ) (hr : r ∈ Icc t₀ t₁) := field_time z w basis F (Ft r) T ht cont (regt r hr)
    (fun i k => JointTimeDerivative.square (fun t => F t i (w k)) (fun t => Ft t i (w k))
      (fun t => cont t i k) (contFt i k) (fun t ht' => der t ht' i k) r hr)
  refine ⟨fun r hr v => (field (F r) (reg r hr) _ (blocks v)).1,
    fun r hr v => (field (F r) (reg r hr) _ v).2,
    fun r hr v => (derivative r hr).2 _ (blocks v),?_,fun r hr m _ k _ => (derivative r hr).1 m k⟩
  intro r hr y
  have e := actual_rate W hn out z w basis (F r) (A r) (B r) y (h.symbolBound r hr)
    (h.symbolSum r hr) (h.coeffSum r hr) (h.cancellation r hr) h.posH h.posA h.posB hm
    (h.decayH r hr) (h.decayA r hr) (h.decayB r hr)
    (fun v => (field (F r) (reg r hr) (positions W) v).2)
  apply e.trans
  have m : 0 ≤ GalerkinCoercivity.mass (positions W) (blocks y) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add_right (h.masses r hr) _) _) m
#print axioms geometric_forms
end
end Schlafli.GeometricHigherOrderForms
