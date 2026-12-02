import Schlafli.PhysicalCutoffSequence
import Schlafli.DifferentiatedGalerkinLimit

namespace Schlafli.GeometricClassicalEvolution
open Set PhysicalGalerkin ThreeMovingPencil ThreeMovingGeometry GeometricFourierControl
open FrequencyGain GeometricSymbolEnergy SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitPhysical SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open DifferentiatedGalerkinLimit TorusEvolutionEnergy
noncomputable section
theorem on_cylinder {a b : ℝ} (hab : a < b) (z : Jet) (hz : Good z)
    (D : ℝ → Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (cd : ∀ t j i l, Continuous (fun y => D t j y i l))
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b)
    (matchA : ∀ t ∈ Icc a b, ∀ j, first hab.le A t j = realBlock (D t j) (cd t j))
    (CA CB : ℝ) (ha : 0 ≤ CA) (hb : 0 ≤ CB)
    (aReg : ∀ t ∈ Icc a b, ∀ j, EntryFour (realBlock (D t j) (cd t j)) CA)
    (bReg : ∀ t ∈ Icc a b, EntryFour (lower hab.le B t) CB)
    (CF C L : GeometricFourierControl.Index → ℝ) (hCF : ∀ i, 0 ≤ CF i) (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (small : (∑ i, CF i*‖unitOp i‖)*radius4 ≤ 81/1600)
    (fCont : ∀ t i k, Continuous (perturb (D t) z i (GeometricFourierControl.w k)).uncurry)
    (fReg : ∀ t ∈ Icc a b, ∀ i k, PeriodicFour (perturb (D t) z i (GeometricFourierControl.w k)) (CF i))
    (reg : ∀ t ∈ Icc a b, ∀ i d, d ∈ directions → PeriodicFour (gramEntry (D t) i d) (C i))
    (diff : ∀ t ∈ Icc a b, ∀ i d e, d ∈ directions → e ∈ directions →
      PeriodicFour (fun x y => gramEntry (D t) i d x y-gramEntry (D t) i e x y) (L i*‖d-e‖))
    (Ft : ℝ → GeometricFourierControl.Index → Direction → ℝ → ℝ → ℂ) (T : GeometricFourierControl.Index → ℝ) (ht : ∀ i, 0 ≤ T i)
    (regt : ∀ t ∈ Icc a b, ∀ i k, PeriodicFour (Ft t i (GeometricFourierControl.w k)) (T i))
    (contFt : ∀ i k, Continuous (fun p : ℝ × (ℝ × ℝ) => Ft p.1 i (GeometricFourierControl.w k) p.2.1 p.2.2))
    (der : ∀ t ∈ Icc a b, ∀ i k, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => perturb (D r) z i (GeometricFourierControl.w k) x y) (Ft t i (GeometricFourierControl.w k) x y) (Icc a b) t) :
    ∃ M G H : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ 0 ≤ H ∧ ∀ (f : Comps → Slab a b),
    (∀ j p k, ContDiffOn ℝ Order (fun t => first hab.le A t j p k) (Icc a b)) →
    (∀ p k, ContDiffOn ℝ Order (fun t => lower hab.le B t p k) (Icc a b)) →
    (∀ p, ContDiffOn ℝ Order (fun t => src hab.le f t p) (Icc a b)) →
    ∀ (P F : ℕ → ℝ), (∀ m, 0<m → ∀ r∈Icc a b,
      DataAt m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) →
    ∃ z : SmoothGalerkinLimit.Index → Trace a b,
      let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      ∀ i (q : Mode → ℂ) (s : ℕ) (Q : ℝ), 0≤Q → (∀ k, ‖q k‖≤Q*growth k^s) →
      ∀ (t : Time a b) (x : Space), (81/1600:ℝ)*‖field (fun k => z (i,k)) q (t,x)‖^2 ≤
        (Q*SmoothGalerkinLimitTrials.radius)^2 * DifferentiatedGalerkinTrace.bound a b (81/1600) M G H P F (s+2) t := by
  obtain ⟨M,G,H,hM,hG,hH,forms⟩ := PhysicalCutoffSequence.reference_forms hab z hz D cd (lower hab.le B)
    CA CB ha hb aReg bReg CF C L hCF hc hl small fCont fReg reg diff Ft T ht regt contFt der
  refine ⟨M,G,H,hM,hG,hH,?_⟩
  intro f af bf ff P F data
  apply physical_solution hab PhysicalCutoffSequence.window PhysicalCutoffSequence.multiplier
    PhysicalCutoffSequence.bounded PhysicalCutoffSequence.off PhysicalCutoffSequence.approx
    A B f af bf ff
    (fun _ t => geometricField z GeometricFourierControl.w unitOp (perturb (D t) z))
    (fun _ t => CutoffCommutator.symCell (fun d k => symbolCoeff unitOp (Ft t) d (GeometricFourierControl.w k)))
    (by norm_num) hM hG hH ?_ P F data
  intro n
  let h := forms n
  refine ⟨h.coercive,h.bounded,h.time,?_,h.derivative⟩
  intro r hr v
  have e := h.principal r hr v
  simpa only [show first hab.le A r = (fun j => realBlock (D r j) (cd r j)) from funext (matchA r hr)] using e
#print axioms on_cylinder
end
end Schlafli.GeometricClassicalEvolution
