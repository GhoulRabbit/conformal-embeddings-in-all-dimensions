import Schlafli.PhysicalSmoothPDE
import Schlafli.DifferentiatedGalerkinTimeIntegral

namespace Schlafli.PhysicalSmoothSobolev
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit
open DifferentiatedGalerkinSobolev DifferentiatedGalerkinTimeIntegral
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000

/-- One actual field, constructed from the physical variable-coefficient equation,
is jointly C-infinity in time and space and satisfies the same sharp Sobolev
estimate with time-integrated, same-order input norms. -/
theorem smooth_solution_rapid {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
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
      ∀ (d : ℕ) (low E₃ F₃ : ℝ) (Em Fm : ℝ → ℝ), ContinuousOn Em (Icc a b) → ContinuousOn Fm (Icc a b) → 0≤low →
        (∀ r∈Icc a b, Summable (weighted 1 (envelope (first hab.le A r) (lower hab.le B r))) ∧
          (moment 1 (first hab.le A r) (lower hab.le B r))^2≤low) →
        (∀ r∈Icc a b, Spectrum 3 (first hab.le A r) (lower hab.le B r) (src hab.le f r) E₃ F₃) →
        (∀ r∈Icc a b, Spectrum (d+1) (first hab.le A r) (lower hab.le B r) (src hab.le f r) (Em r) (Fm r)) →
        ∀ i t, t∈Icc a b → Summable (smass (d+1) (slice hab.le (V i) t)) ∧
          c*normSq (d+1) (slice hab.le (V i) t) ≤ integralBound a b c M G H low E₃ F₃ d Em Fm t := by
  obtain ⟨u,ini,sm,ode,en⟩ := DifferentiatedGalerkinFamily.family hab W σ (fun n k _ => hs n k)
    (first hab.le A) (lower hab.le B) (src hab.le f) ha hb hf S D hc hm hg hh forms (fun m => P (m+3)) (fun m => F (m+3))
    (fun m _ r hr => ⟨(data (m+3) (by omega) r hr).matrices,(data (m+3) (by omega) r hr).lower,(data (m+3) (by omega) r hr).forcing⟩)
  have eqn (n r) (hr : r∈Icc a b) : HasDerivWithinAt (u n)
      (fun i => (σ n i.2.val:ℂ)*coeff i.2.val (slabRhs hab.le A B f (damp (σ n) (u n r)) r i.1)) (Icc a b) r := by
    simpa only [velocity,TorusEvolutionEnergy.force,src,first,lower,slabRhs,map_add,mul_add,Pi.add_def] using ode n r hr
  have init (i : Comps) : Tendsto (fun n => synth (u n a) i) atTop (𝓝 0) := by
    have z (n : ℕ) : synth (u n a) i = 0 := by
      ext x; simp [synth,ini,ContinuousMap.sum_apply]
    simpa only [z] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:Field)) atTop (𝓝 0))
  obtain ⟨φ,_,z,vz,vt,vs,converges⟩ := classical_limit hab.le W σ hs off approx A B f u
    (fun n => (sm n).continuousOn) eqn (fun _ => 0) init en
  refine ⟨z,vz,vt,vs,?_,?_,?_,?_⟩
  · intro i t
    exact SmoothGalerkinLimitJets.actual_spatial_smooth W u (fun n => (sm n).continuousOn) en i φ _ (converges i) t
  · apply PhysicalSmoothPDE.smooth_of_physical_pde hab.le A B f (fun m => P (m+3)) (fun m => F (m+3)) _ aReg bReg fReg z _ vt
    · intro m hm t
      have hd := data (m+3) (by omega) t t.property
      have hq : DataAt m (first hab.le A t) (lower hab.le B t) (src hab.le f t) (P (m+3)) (F (m+3)) :=
        ⟨hd.matrices,hd.lower,hd.forcing⟩
      change DataAt m (fun j i l => (A j i l).curry (projIcc a b hab.le t.val))
        (fun i l => (B i l).curry (projIcc a b hab.le t.val)) (fun i => (f i).curry (projIcc a b hab.le t.val)) _ _ at hq
      rwa [projIcc_of_mem hab.le t.property] at hq
    · intro i
      exact SmoothGalerkinLimitJets.rapid_of_output W u (fun n => (sm n).continuousOn) en i φ _ (converges i)
  · exact fun i => SmoothGalerkinLimitJets.rapid_of_output W u (fun n => (sm n).continuousOn) en i φ _ (converges i)
  intro d low E₃ F₃ Em Fm cE cF hl lo th hi i t ht
  apply DifferentiatedGalerkinSharpTrace.pass hab.le u (fun n => (sm n).continuousOn) φ i (d+1) t ht _
    (converges i (fun _ => 1) 0 1 (by simp)) hc
  intro n
  exact DifferentiatedGalerkinTimeIntegral.finite (W n) d (σ n) (fun k _ => hs n k) _ _ _ (S n) (D n)
    hc hm hg hh hl (forms n) lo th Em Fm cE cF hi (u n) (ini n) (ode n) t ht

theorem smooth_solution {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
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
      ∀ (d : ℕ) (low E₃ F₃ : ℝ) (Em Fm : ℝ → ℝ), ContinuousOn Em (Icc a b) → ContinuousOn Fm (Icc a b) → 0≤low →
        (∀ r∈Icc a b, Summable (weighted 1 (envelope (first hab.le A r) (lower hab.le B r))) ∧
          (moment 1 (first hab.le A r) (lower hab.le B r))^2≤low) →
        (∀ r∈Icc a b, Spectrum 3 (first hab.le A r) (lower hab.le B r) (src hab.le f r) E₃ F₃) →
        (∀ r∈Icc a b, Spectrum (d+1) (first hab.le A r) (lower hab.le B r) (src hab.le f r) (Em r) (Fm r)) →
        ∀ i t, t∈Icc a b → Summable (smass (d+1) (slice hab.le (V i) t)) ∧
          c*normSq (d+1) (slice hab.le (V i) t) ≤ integralBound a b c M G H low E₃ F₃ d Em Fm t := by
  obtain ⟨z,iz,dt,dx,sp,reg,_,est⟩ := smooth_solution_rapid hab W σ hs off approx A B f aReg bReg fReg
    ha hb hf S D hc hm hg hh forms P F data
  exact ⟨z,iz,dt,dx,sp,reg,est⟩

#print axioms smooth_solution_rapid
#print axioms smooth_solution
end
end Schlafli.PhysicalSmoothSobolev
