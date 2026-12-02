import Schlafli.DifferentiatedGalerkinStageSlope

namespace Schlafli.DifferentiatedGalerkinChosen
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

/-- This is a certificate for one specified choice of Fourier traces. It is
polymorphic in all majorants, so the same solution can be tested with any
subsequent choice of high/low scales and any Newton forcing amplitude. -/
structure Certificate {a b : ℝ} (ab : a≤b)
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
    (c M G H : ℝ) (z : Index → Trace a b) : Prop where
  rapid : ∀ i, Rapid (fun k => z (i,k))
  equation : ∀ i t, t∈Icc a b → HasDerivWithinAt
    (slice ab (field (fun k => z (i,k)) (fun _ => 1)))
    (slice ab (Rhs A B f (fun l => field (fun k => z (l,k)) (fun _ => 1))
      (fun j l => field (fun k => z (l,k)) (fun k => mult k j)) i) t) (Icc a b) t
  estimate : ∀ (d : ℕ) (low E₃ F₃ : ℝ) (Em Fm : ℝ → ℝ), ContinuousOn Em (Icc a b) → ContinuousOn Fm (Icc a b) → 0≤low →
    (∀ r∈Icc a b, Summable (weighted 1 (envelope (first ab A r) (lower ab B r))) ∧ (moment 1 (first ab A r) (lower ab B r))^2≤low) →
    (∀ r∈Icc a b, Spectrum 3 (first ab A r) (lower ab B r) (src ab f r) E₃ F₃) →
    (∀ r∈Icc a b, Spectrum (d+1) (first ab A r) (lower ab B r) (src ab f r) (Em r) (Fm r)) →
    ∀ i t, t∈Icc a b → Summable (smass (d+1) (slice ab (field (fun k => z (i,k)) (fun _ => 1)) t)) ∧
      c*normSq (d+1) (slice ab (field (fun k => z (i,k)) (fun _ => 1)) t) ≤ integralBound a b c M G H low E₃ F₃ d Em Fm t

/-- All estimates refer to the prescribed traces z. In particular two invocations
with different amplitudes give results about the very same solution. -/
theorem given_z {I : Type*} {a b : ℝ} (hab : a<b) 
    (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (A : I → Fin 2 → Comps → Comps → Slab a b) (B : I → Comps → Comps → Slab a b)
    (f : I → Comps → Slab a b)
    (aReg : ∀ n j i l, ContDiffOn ℝ ∞ (lift hab.le (A n j i l)) (region a b))
    (bReg : ∀ n i l, ContDiffOn ℝ ∞ (lift hab.le (B n i l)) (region a b))
    (fReg : ∀ n i, ContDiffOn ℝ ∞ (lift hab.le (f n i)) (region a b))
    {c M G H low E₃ L : ℝ} (hc : 0<c) (hm : 0≤M) (hl : 0≤low) (hL : 0≤L)
    (z : I → Index → Trace a b) (cert : ∀ n, Certificate hab.le (A n) (B n) (f n) c M G H (z n))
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
    ∀ q i (s : Word), Bound T (fun n => (T n)^2*h n) a b (q+s.length)
      (fun n x => jet hab.le x q (jets (fun k => z n (i,k)) s)) := by
  let U := fun n (i : Comps) => jets (fun k => z n (i,k))
  have towers (n i) : Tower (U n i) := PhysicalInputJetTower.tower _ (series_jets _ ((cert n).rapid i))
  have spatial := spatial_stages (c:=c) (G:=G) (H:=H) (low:=low) (E₃:=E₃) hab.le hc hm hL T h ht hh U towers X Y hX hY
    (fun n d i t ti => (cert n).estimate d low E₃ (L*(h n)^2) _ _ continuousOn_const continuousOn_const hl
      (lo n) (mid n) (hi n (d+1) (by omega)) i t ti)
  apply stages hab.le T (fun n => (T n)^2*h n) ht (fun n => mul_nonneg (sq_nonneg _) (hh n))
    (fun n j i l => raw (A n j i l)) (fun n i l => raw (B n i l)) (fun n i => raw (f n i)) U _ ca _ spatial
  · intro n
    apply physical hab.le (A n) (B n) (f n) (z n) (fun m => P n (m+3)) (fun m => F n (m+3)) _
      (aReg n) (bReg n) (fReg n) (cert n).rapid (cert n).equation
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

#print axioms given_z
end
end Schlafli.DifferentiatedGalerkinChosen
