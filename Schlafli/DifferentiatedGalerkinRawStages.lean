import Schlafli.DifferentiatedGalerkinPhysicalStages

namespace Schlafli.DifferentiatedGalerkinRawStages
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit
open DifferentiatedGalerkinSobolev DifferentiatedGalerkinTimeIntegral DifferentiatedGalerkinStageSlope
open DifferentiatedGalerkinMixedWords DifferentiatedGalerkinMixedEquation DifferentiatedGalerkinMixedGrowth
open DifferentiatedGalerkinActualNorm
open SpatialJetCalculus SpatialJetSmooth SpatialJetGradient
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open SmoothGalerkinLimitJets SmoothGalerkinLimitDataJets SmoothGalerkinLimitSpectral
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

/-- Simultaneously construct all stages from their physical Galerkin equations.
There is no bound on any solution among the inputs. Each temporal or spatial
derivative increases the cutoff exponent by one, with a fixed 2D Sobolev cost. -/
theorem solution {I : Type*} {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, |σ n k|≤1) (off : ∀ n k, k∉W n → σ n k=0)
    (approx : ∀ k, Tendsto (fun n => (σ n k:ℂ)) atTop (𝓝 1))
    (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (A : I → Fin 2 → Comps → Comps → Slab a b) (B : I → Comps → Comps → Slab a b)
    (f : I → Comps → Slab a b)
    (aReg : ∀ n j i l, ContDiffOn ℝ ∞ (lift hab.le (A n j i l)) (region a b))
    (bReg : ∀ n i l, ContDiffOn ℝ ∞ (lift hab.le (B n i l)) (region a b))
    (fReg : ∀ n i, ContDiffOn ℝ ∞ (lift hab.le (f n i)) (region a b))
    (ha : ∀ n j p k, ContDiffOn ℝ Order (fun t => first hab.le (A n) t j p k) (Icc a b))
    (hb : ∀ n p k, ContDiffOn ℝ Order (fun t => lower hab.le (B n) t p k) (Icc a b))
    (hf : ∀ n p, ContDiffOn ℝ Order (fun t => src hab.le (f n) t p) (Icc a b))
    (S D : I → ℕ → ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hH : 0≤H)
    (forms : ∀ n k, Forms (a:=a) (b:=b) (W k) (S n k) (D n k) (σ k) (first hab.le (A n)) (lower hab.le (B n)) c M G H)
    (P F : ℕ → ℝ) (P₄ P₃ F₃ : ℝ)
    (lo : ∀ n r, r∈Icc a b →
      (∀ j i l, PureBound 4 (first hab.le (A n) r j i l) P₄) ∧
      (∀ i l, PureBound 4 (lower hab.le (B n) r i l) P₄))
    (mid : ∀ n r, r∈Icc a b → AtOrder 3 (first hab.le (A n) r) (lower hab.le (B n) r)
      (src hab.le (f n) r) P₃ (F₃*h n))
    (data : ∀ n m, 0<m → ∀ r∈Icc a b, AtOrder m (first hab.le (A n) r) (lower hab.le (B n) r)
      (src hab.le (f n) r) (P m*(T n)^m) (F m*(T n)^m*h n))
    (ca : ∀ q e s, Bound T (fun _ => 1) a b (q+s.length) (fun n x => jet hab.le x q
      (ent (fun j i l => raw (A n j i l)) (fun i l => raw (B n i l)) e s)))
    (cf : ∀ q i s, Bound T h a b (q+s.length) (fun n x => jet hab.le x q (raw (f n i) s))) :
    ∃ z : I → Index → Trace a b,
      let U := fun n i => jets (fun k => z n (i,k))
      (∀ n i, slice hab.le (U n i []) a=0) ∧
      (∀ n i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (U n i []))
        (slice hab.le (Rhs (A n) (B n) (f n) (fun l => U n l []) (fun j l => U n l [j]) i) t) (Icc a b) t) ∧
      (∀ n i, Tower (U n i)) ∧ (∀ n i, smooth hab.le ∞ (U n i)) ∧
      ∀ q i (s : Word), Bound T (fun n => (T n)^2*h n) a b (q+s.length)
        (fun n x => jet hab.le x q (U n i s)) := by
  let X := fun m => matrixSup m (P m)
  let Y := fun m => forcingSup m (F m)
  apply DifferentiatedGalerkinPhysicalStages.solution hab W σ hs off approx T h ht hh A B f aReg bReg fReg
    ha hb hf S D hc hm hg hH (low:=coefficientBound 1 P₄) (E₃:=matrixSup 3 P₃) (L:=forcingSup 3 F₃)
    (sq_nonneg _) (by unfold forcingSup; positivity) forms (fun n m => P m*(T n)^m) (fun n m => F m*(T n)^m*h n)
    data X Y (fun m => by dsimp [X,matrixSup]; positivity) (fun m => by dsimp [Y,forcingSup]; positivity) _ _ _ ca cf
  · intro n r hr
    have h := coefficient_moment 1 (first hab.le (A n) r) (lower hab.le (B n) r) (lo n r hr).1 (lo n r hr).2
    have nn : 0≤moment 1 (first hab.le (A n) r) (lower hab.le (B n) r) := by
      unfold moment; apply tsum_nonneg; intro k; unfold weighted envelope scalarSize rho; positivity
    exact ⟨h.1,pow_le_pow_left₀ nn h.2 2⟩
  · intro n r hr
    have sp := uniform_spectrum (mid n r hr)
    exact ⟨sp.coeffSum,sp.sourceSum,sp.coeffBound,sp.sourceBound.trans_eq (by unfold forcingSup;ring)⟩
  · intro n m mpos r hr
    have sp := uniform_spectrum (data n m mpos r hr)
    exact ⟨sp.coeffSum,sp.sourceSum,sp.coeffBound.trans_eq (by dsimp [X,matrixSup];ring),
      sp.sourceBound.trans_eq (by dsimp [Y,forcingSup];ring)⟩

#print axioms solution
end
end Schlafli.DifferentiatedGalerkinRawStages
