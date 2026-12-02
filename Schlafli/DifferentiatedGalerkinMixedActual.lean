import Schlafli.DifferentiatedGalerkinActualNorm
import Schlafli.PhysicalSmoothSobolev
import Schlafli.DifferentiatedGalerkinMixedGrowth

namespace Schlafli.DifferentiatedGalerkinMixedActual
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit
open DifferentiatedGalerkinActualNorm
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open DifferentiatedGalerkinMixedEquation DifferentiatedGalerkinMixedWords DifferentiatedGalerkinMixedGrowth
open scoped Topology ContDiff
noncomputable section

/-- The smooth physical PDE solution with a tame estimate using only the actual
time integral of the squared, same-order Sobolev norms at high frequencies. -/
theorem mixed_solution {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, |σ n k|≤1) (off : ∀ n k, k∉W n → σ n k=0)
    (approx : ∀ k, Tendsto (fun n => (σ n k:ℂ)) atTop (𝓝 1))
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
    (aReg : ∀ j i l, ContDiffOn ℝ ∞ (SpatialJetSmooth.lift hab.le (A j i l)) (SpatialJetSmooth.region a b))
    (bReg : ∀ i l, ContDiffOn ℝ ∞ (SpatialJetSmooth.lift hab.le (B i l)) (SpatialJetSmooth.region a b))
    (fReg : ∀ i, ContDiffOn ℝ ∞ (SpatialJetSmooth.lift hab.le (f i)) (SpatialJetSmooth.region a b))
    (ha : ∀ j p k, ContDiffOn ℝ Order (fun t => first hab.le A t j p k) (Icc a b))
    (hb : ∀ p k, ContDiffOn ℝ Order (fun t => lower hab.le B t p k) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => src hab.le f t p) (Icc a b))
    (S D : ℕ → ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (forms : ∀ n, Forms (a:=a) (b:=b) (W n) (S n) (D n) (σ n) (first hab.le A) (lower hab.le B) c M G H)
    (P F : ℕ → ℝ) (data : ∀ m, 0<m → ∀ r∈Icc a b,
      AtOrder m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) :
    ∃ z : Index → Trace a b,
      let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      (∀ i (t : Time a b), ContDiff ℝ Order (fun p : ℝ×ℝ => V i (t,point p.1 p.2))) ∧
      (∀ i, SpatialJetSmooth.smooth hab.le ∞ (SmoothGalerkinLimitJets.jets (fun k => z (i,k)))) ∧
      (∀ i, SmoothGalerkinLimitSpectral.Rapid (fun k => z (i,k))) ∧
      (∀ q i s x t, t∈Ioo a b →
        jet hab.le x q (SmoothGalerkinLimitJets.jets (fun k => z (i,k)) s) t =
        value hab.le x (fun j k l => raw (A j k l)) (fun k l => raw (B k l)) (fun k => raw (f k))
          (fun l => SmoothGalerkinLimitJets.jets (fun k => z (l,k))) (iterate q (.state i s)) t) ∧
      ∀ d i t, t∈Icc a b → Summable (smass (d+1) (slice hab.le (V i) t)) ∧
        c*normSq (d+1) (slice hab.le (V i) t) ≤
          DifferentiatedGalerkinTimeIntegral.integralBound a b c M G H (coefficientBound 1 (P 4))
            (matrixSup 3 (P 3)) (forcingSup 3 (F 3)) d
            (fun r => channelSq (d+1) (first hab.le A r) (lower hab.le B r))
            (fun r => sourceSq (d+1) (src hab.le f r)) t := by
  obtain ⟨z,iz,tz,sz,cz,jz,rapid,est⟩ := PhysicalSmoothSobolev.smooth_solution_rapid hab W σ hs off approx A B f aReg bReg fReg ha hb hf
    S D hc hm hg hh forms P F data
  refine ⟨z,iz,tz,sz,cz,jz,rapid,?_,?_⟩
  · apply physical hab.le A B f z (fun m => P (m+3)) (fun m => F (m+3)) _ aReg bReg fReg rapid tz
    intro m _ t
    have hd := data (m+3) (by omega) t t.property
    have hq : DataAt m (first hab.le A t) (lower hab.le B t) (src hab.le f t) (P (m+3)) (F (m+3)) :=
      ⟨hd.matrices,hd.lower,hd.forcing⟩
    change DataAt m (fun j i l => (A j i l).curry (projIcc a b hab.le t.val))
      (fun i l => (B i l).curry (projIcc a b hab.le t.val)) (fun i => (f i).curry (projIcc a b hab.le t.val)) _ _ at hq
    rwa [projIcc_of_mem hab.le t.property] at hq
  intro d i t ht
  obtain ⟨ca,cf,low,mid⟩ := actual_inputs (d+1) _ _ _ (fun j p l => (ha j p l).continuousOn)
    (fun p l => (hb p l).continuousOn) (fun p => (hf p).continuousOn) P F data
  exact est d _ _ _ _ _ ca cf (sq_nonneg _) low mid (fun r hr => own_spectrum (data (d+1) (by omega) r hr)) i t ht

#print axioms mixed_solution
end
end Schlafli.DifferentiatedGalerkinMixedActual


