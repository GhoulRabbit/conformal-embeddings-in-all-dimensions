import Schlafli.DifferentiatedGalerkinFiniteOrder

namespace Schlafli.DifferentiatedGalerkinFiniteChosen
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit
open DifferentiatedGalerkinSobolev DifferentiatedGalerkinTimeIntegral DifferentiatedGalerkinStageSlope
open DifferentiatedGalerkinMixedWords DifferentiatedGalerkinMixedEquation DifferentiatedGalerkinMixedGrowth
open SpatialJetCalculus SpatialJetSmooth SpatialJetGradient
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open SmoothGalerkinLimitJets SmoothGalerkinLimitDataJets SmoothGalerkinLimitSpectral
open DifferentiatedGalerkinChosen DifferentiatedGalerkinSobolevPoint DifferentiatedGalerkinFiniteOrder
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

theorem spatial_at {I : Type*} {a b c M G H low E₃ L : ℝ} (ab : a≤b)
    (hc : 0<c) (hM : 0≤M) (hL : 0≤L) (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (U : I → Comps → Family a b) (towers : ∀ n i, Tower (U n i))
    (X Y : ℕ → ℝ) (hX : ∀ q,0≤X q) (hY : ∀ q,0≤Y q)
    (i : Comps) (s : Word)
    (estimate : ∀ n t, t∈Icc a b →
      Summable (smass (s.length+2) (slice ab (U n i []) t)) ∧
      c*normSq (s.length+2) (slice ab (U n i []) t) ≤ integralBound a b c M G H low E₃ (L*(h n)^2) (s.length+1)
        (fun _ => X (s.length+2)*((T n)^(s.length+2))^2)
        (fun _ => Y (s.length+2)*((T n)^(s.length+2))^2*(h n)^2) t) :
    Bound T (fun n => (T n)^2*h n) a b s.length (fun n x => axis ab x (U n i s)) := by
  let m := s.length+2
  obtain ⟨C,cn,ctrl⟩ := high_uniform (a:=a) (b:=b) (c:=c) (G:=G) (H:=H) (low:=low) (E₃:=E₃)
    (s.length+1) hM hL (X m) (Y m) (hX _) (hY _)
  have rad : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  let R := Real.sqrt (DifferentiatedGalerkinData.radius*C/c)
  have rp : 0≤R := Real.sqrt_nonneg _
  refine ⟨(2*Real.pi)^s.length*R,mul_nonneg (by positivity) rp,fun n x t hti => ?_⟩
  have ti : t∈Icc a b := ⟨hti.1.le,hti.2.le⟩
  obtain ⟨sm,est⟩ := estimate n t ti
  let g := slice ab (U n i []) t
  have cv : c*normSq m g≤C*((T n)^m*h n)^2 := est.trans (ctrl _ _ _ (ht _) (hh _) ti)
  have tn := zero_le_one.trans (ht n)
  have nn : 0≤normSq m g := tsum_nonneg fun _ => sq_nonneg _
  have high : Real.sqrt (DifferentiatedGalerkinData.radius*normSq m g) ≤ R*((T n)^m*h n) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg rp (mul_nonneg (pow_nonneg tn _) (hh n)))).mp
    rw [Real.sq_sqrt (mul_nonneg rad nn),mul_pow,show R^2=_ from Real.sq_sqrt (div_nonneg (mul_nonneg rad cn) hc.le)]
    calc
      _ ≤ DifferentiatedGalerkinData.radius*(C*((T n)^m*h n)^2/c) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le cv)) rad
      _ = _ := by ring
  have pt := pointwise ab (U n i) (towers n i) s t ti (dx x) sm
  exact pt.trans ((mul_le_mul_of_nonneg_left high (by positivity : 0≤(2*Real.pi)^s.length)).trans_eq
    (by change _ = ((2*Real.pi)^s.length*R)*(T n)^s.length*((T n)^2*h n); dsimp [m];rw [pow_add];ring))


/-- Re-estimate a prescribed solution at orders ≤J. The forcing can be small at only this finite set of orders. All higher derivatives are merely qualitative. -/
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
    (J : ℕ) (X Y : ℕ → ℝ) (hX : ∀ m,0≤X m) (hY : ∀ m,0≤Y m)
    (lo : ∀ n r, r∈Icc a b → Summable (weighted 1 (envelope (first hab.le (A n) r) (lower hab.le (B n) r))) ∧
      (moment 1 (first hab.le (A n) r) (lower hab.le (B n) r))^2≤low)
    (mid : ∀ n r, r∈Icc a b → Spectrum 3 (first hab.le (A n) r) (lower hab.le (B n) r) (src hab.le (f n) r) E₃ (L*(h n)^2))
    (hi : ∀ n m, 0<m → m≤J+2 → ∀ r∈Icc a b, Spectrum m (first hab.le (A n) r) (lower hab.le (B n) r) (src hab.le (f n) r)
      (X m*((T n)^m)^2) (Y m*((T n)^m)^2*(h n)^2))
    (ca : ∀ q e (s : Word), q+s.length≤J → Bound T (fun _ => 1) a b (q+s.length) (fun n x => jet hab.le x q
      (ent (fun j i l => raw (A n j i l)) (fun i l => raw (B n i l)) e s)))
    (cf : ∀ q i (s : Word), q+s.length≤J → Bound T h a b (q+s.length) (fun n x => jet hab.le x q (raw (f n i) s))) :
    ∀ q i (s : Word), q+s.length≤J → Bound T (fun n => (T n)^2*h n) a b (q+s.length)
      (fun n x => jet hab.le x q (jets (fun k => z n (i,k)) s)) := by
  let U := fun n (i : Comps) => jets (fun k => z n (i,k))
  have towers (n i) : Tower (U n i) := PhysicalInputJetTower.tower _ (series_jets _ ((cert n).rapid i))
  have spatial (i : Comps) (s : Word) (sj : s.length≤J) :=
    spatial_at (c:=c) (G:=G) (H:=H) (low:=low) (E₃:=E₃) hab.le hc hm hL T h ht hh U towers X Y hX hY i s
      (fun n t ti => (cert n).estimate (s.length+1) low E₃ (L*(h n)^2) _ _ continuousOn_const continuousOn_const hl
        (lo n) (mid n) (hi n (s.length+2) (by omega) (by omega)) i t ti)
  intro qstar istar sstar sj
  apply stages_at hab.le T (fun n => (T n)^2*h n) ht (fun n => mul_nonneg (sq_nonneg _) (hh n))
    (fun n j i l => raw (A n j i l)) (fun n i l => raw (B n i l)) (fun n i => raw (f n i)) U J qstar istar sstar sj _ ca _ spatial
  · intro n x t ti
    apply physical hab.le (A n) (B n) (f n) (z n) (fun m => P n (m+3)) (fun m => F n (m+3)) _
      (aReg n) (bReg n) (fReg n) (cert n).rapid (cert n).equation qstar istar sstar x t ti
    intro m _ t
    have hd := data n (m+3) (by omega) t t.property
    have hq : DataAt m (first hab.le (A n) t) (lower hab.le (B n) t) (src hab.le (f n) t)
      (P n (m+3)) (F n (m+3)) := ⟨hd.matrices,hd.lower,hd.forcing⟩
    change DataAt m (fun j i l => (A n j i l).curry (projIcc a b hab.le t.val))
      (fun i l => (B n i l).curry (projIcc a b hab.le t.val)) (fun i => (f n i).curry (projIcc a b hab.le t.val)) _ _ at hq
    rwa [projIcc_of_mem hab.le t.property] at hq
  · intro q i s ord
    obtain ⟨C,cpos,step⟩ := cf q i s ord
    refine ⟨C,cpos,fun n x t ti => (step n x t ti).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg cpos (pow_nonneg (zero_le_one.trans (ht n)) _))
    exact le_mul_of_one_le_left (hh n) (one_le_pow₀ (ht n))

#print axioms given_z
end
end Schlafli.DifferentiatedGalerkinFiniteChosen
