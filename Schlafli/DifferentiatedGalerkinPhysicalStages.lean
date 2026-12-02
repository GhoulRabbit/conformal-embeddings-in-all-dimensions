import Schlafli.DifferentiatedGalerkinStageSlope

namespace Schlafli.DifferentiatedGalerkinPhysicalStages
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit
open DifferentiatedGalerkinSobolev DifferentiatedGalerkinTimeIntegral DifferentiatedGalerkinStageSlope
open DifferentiatedGalerkinMixedWords DifferentiatedGalerkinMixedEquation DifferentiatedGalerkinMixedGrowth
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
    (S D : I → ℕ → ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H low E₃ L : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hH : 0≤H) (hl : 0≤low) (hL : 0≤L)
    (forms : ∀ n k, Forms (a:=a) (b:=b) (W k) (S n k) (D n k) (σ k) (first hab.le (A n)) (lower hab.le (B n)) c M G H)
    (P F : I → ℕ → ℝ) (data : ∀ n m, 0<m → ∀ r∈Icc a b,
      AtOrder m (first hab.le (A n) r) (lower hab.le (B n) r) (src hab.le (f n) r) (P n m) (F n m))
    (X Y : ℕ → ℝ) (hX : ∀ m,0≤X m) (hY : ∀ m,0≤Y m)
    (lo : ∀ n r, r∈Icc a b → Summable (weighted 1 (envelope (first hab.le (A n) r) (lower hab.le (B n) r))) ∧
      (moment 1 (first hab.le (A n) r) (lower hab.le (B n) r))^2≤low)
    (mid : ∀ n r, r∈Icc a b → Spectrum 3 (first hab.le (A n) r) (lower hab.le (B n) r) (src hab.le (f n) r) E₃ (L*(h n)^2))
    (hi : ∀ n m, 0<m → ∀ r∈Icc a b, Spectrum m (first hab.le (A n) r) (lower hab.le (B n) r) (src hab.le (f n) r)
      (X m*((T n)^m)^2) (Y m*((T n)^m)^2*(h n)^2))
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
  let sol (n : I) := PhysicalSmoothSobolev.smooth_solution_rapid hab W σ hs off approx (A n) (B n) (f n)
    (aReg n) (bReg n) (fReg n) (ha n) (hb n) (hf n) (S n) (D n) hc hm hg hH (forms n) (P n) (F n) (data n)
  choose z ini ode spaced reg smooth rapid est using sol
  let U := fun n (i : Comps) => jets (fun k => z n (i,k))
  have towers (n i) : Tower (U n i) := PhysicalInputJetTower.tower _ (series_jets _ (rapid n i))
  have spatial := spatial_stages (c:=c) (G:=G) (H:=H) (low:=low) (E₃:=E₃) hab.le hc hm hL T h ht hh U towers X Y hX hY
    (fun n d i t ti => est n d low E₃ (L*(h n)^2) _ _ continuousOn_const continuousOn_const hl
      (lo n) (mid n) (hi n (d+1) (by omega)) i t ti)
  refine ⟨z,ini,?_,towers,smooth,?_⟩
  · intro n i t ti
    simpa only [U,jets,symbol,mul_one] using ode n i t ti
  apply stages hab.le T (fun n => (T n)^2*h n) ht (fun n => mul_nonneg (sq_nonneg _) (hh n))
    (fun n j i l => raw (A n j i l)) (fun n i l => raw (B n i l)) (fun n i => raw (f n i)) U _ ca _ spatial
  · intro n
    apply physical hab.le (A n) (B n) (f n) (z n) (fun m => P n (m+3)) (fun m => F n (m+3)) _
      (aReg n) (bReg n) (fReg n) (rapid n) (ode n)
    intro m _ t
    have hd := data n (m+3) (by omega) t t.property
    have hq : DataAt m (first hab.le (A n) t) (lower hab.le (B n) t) (src hab.le (f n) t)
      (P n (m+3)) (F n (m+3)) := ⟨hd.matrices,hd.lower,hd.forcing⟩
    change DataAt m (fun j i l => (A n j i l).curry (projIcc a b hab.le t.val))
      (fun i l => (B n i l).curry (projIcc a b hab.le t.val)) (fun i => (f n i).curry (projIcc a b hab.le t.val)) _ _ at hq
    rwa [projIcc_of_mem hab.le t.property] at hq
  · intro q i s
    obtain ⟨C,cpos,step⟩ := cf q i s
    refine ⟨C,cpos,fun n x t ti => (step n x t ti).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg cpos (pow_nonneg (zero_le_one.trans (ht n)) _))
    exact le_mul_of_one_le_left (hh n) (one_le_pow₀ (ht n))

#print axioms solution
end
end Schlafli.DifferentiatedGalerkinPhysicalStages
