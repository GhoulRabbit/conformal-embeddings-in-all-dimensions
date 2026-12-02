import Schlafli.DifferentiatedGalerkinSharpTrace
import Schlafli.DifferentiatedGalerkinLimit
import Schlafli.SmoothGalerkinLimitJets

namespace Schlafli.DifferentiatedGalerkinSobolev
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Physical input spectra in the ordinary Hᵐ scale. E and F are squared norms. -/
structure Spectrum (m : ℕ) (A : Fin 2 → Block) (B : Block) (f : Comps → Field) (E F : ℝ) : Prop where
  coeffSum : ∀ z : Channel, Summable (smass m (channel A B z))
  sourceSum : ∀ i, Summable (smass m (f i))
  coeffBound : (∑ z : Channel, normSq m (channel A B z)) ≤ E
  sourceBound : sourceSq m f ≤ F

def matrixFactor := DifferentiatedGalerkinData.radius*((1+2*Real.pi)^2*27)
private theorem mf_pos : 0≤matrixFactor := by
  have nr : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  unfold matrixFactor; positivity

private theorem coeff_control (m : ℕ) (A : Fin 2 → Block) (B : Block) (f : Comps → Field) {E F : ℝ}
    (h : Spectrum m A B f E F) :
    Summable (fun k => (weighted m (envelope A B) k)^2) ∧
    DifferentiatedGalerkinData.radius*DifferentiatedGalerkinSharp.coefficientEnergy m A B ≤ matrixFactor*E := by
  have nr : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  have mat := matrix_spectral m A B h.coeffSum
  refine ⟨mat.1,(mul_le_mul_of_nonneg_left mat.2 nr).trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left h.coeffBound mf_pos

def estimate (a b c M G H low : ℝ) (d : ℕ) (E₃ Em F₃ Fm t : ℝ) :=
  let base := DifferentiatedGalerkinSharpClosed.baseBound a b c G H M low (matrixFactor*E₃) F₃
  let K := (G+H+M+M*(2*scale d*low))/c
  gronwallBound 0 K (M*(2*(scale d*(matrixFactor*Em)*base+Fm))) (t-a)

private theorem nonneg_E (m : ℕ) (A : Fin 2 → Block) (B : Block) (f : Comps → Field) {E F : ℝ}
    (h : Spectrum m A B f E F) : 0≤E ∧ 0≤F := by
  have n (g : Field) : 0≤normSq m g := tsum_nonneg fun k => sq_nonneg _
  exact ⟨(Finset.sum_nonneg fun _ _ => n _).trans h.coeffBound,(Finset.sum_nonneg fun _ _ => n _).trans h.sourceBound⟩

theorem finite {a b : ℝ} (W : Finset Mode) (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field) (S D : ℝ → FiniteHilbertEnergy.Kernel Hilbert)
    {c M G H low E₃ Em F₃ Fm : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H) (hl : 0≤low)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (control : ∀ r∈Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧ (moment 1 (A r) (B r))^2≤low)
    (third : ∀ r∈Icc a b, Spectrum 3 (A r) (B r) (f r) E₃ F₃)
    (high : ∀ r∈Icc a b, Spectrum (d+1) (A r) (B r) (f r) Em Fm)
    (u : ℝ → State W) (ini : u a=0)
    (eqn : ∀ r∈Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+TorusEvolutionEnergy.force σ (f r)) (Icc a b) r)
    (t : ℝ) (ht : t∈Icc a b) : c*sobMass (d+1) (u t) ≤ estimate a b c M G H low d E₃ Em F₃ Fm t := by
  have th := nonneg_E _ _ _ _ (third t ht)
  have hi := nonneg_E _ _ _ _ (high t ht)
  apply DifferentiatedGalerkinSharpClosed.zero_data W d S D σ hs A B hc hm hg hh hl
    (mul_nonneg mf_pos th.1) (mul_nonneg mf_pos hi.1) th.2 forms _ _ u _ ini eqn _ _ t ht
  · intro r hr; have h := coeff_control _ _ _ _ (high r hr)
    exact ⟨(control r hr).1,h.1,(control r hr).2,h.2⟩
  · intro r hr; exact coeff_control _ _ _ _ (third r hr)
  · intro r hr; exact (DifferentiatedGalerkinSharpBounds.force 3 σ hs (f r) (third r hr).sourceSum).trans (third r hr).sourceBound
  · intro r hr; exact (DifferentiatedGalerkinSharpBounds.force (d+1) σ hs (f r) (high r hr).sourceSum).trans (high r hr).sourceBound

private theorem unit_gronwall (K ε t : ℝ) :
    gronwallBound 0 K ε t = gronwallBound 0 K 1 t * ε := by
  by_cases h : K=0
  · simp [gronwallBound,h,mul_comm]
  · simp [gronwallBound,h,div_eq_mul_inv]; ring

/-- The high forcing Fm and the product Em·F₃ occur linearly in this squared energy
estimate. All exponential factors are functions of low norms and the strip only. -/
theorem factor (a b c M G H low : ℝ) (d : ℕ) (E₃ Em F₃ Fm t : ℝ) :
    estimate a b c M G H low d E₃ Em F₃ Fm t =
      (gronwallBound 0 ((G+H+M+M*(2*scale d*low))/c) 1 (t-a)*(2*M)) *
        ((scale d*matrixFactor*DifferentiatedGalerkinSharpClosed.baseBound a b c G H M low (matrixFactor*E₃) 1)*Em*F₃+Fm) := by
  unfold estimate DifferentiatedGalerkinSharpClosed.baseBound
  rw [unit_gronwall _ (M*(2*_)) (t-a),unit_gronwall _ (M*(2*F₃)) (b-a),unit_gronwall _ (M*(2*1)) (b-a)]
  ring

/-- A classical physical solution with smooth spatial slices and uniform tame Hᵐ estimates on each time slice, measured against the actual Hᵐ norms of the coefficient fields and forcing. -/
theorem solution {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, |σ n k|≤1) (off : ∀ n k, k∉W n → σ n k=0)
    (approx : ∀ k, Tendsto (fun n => (σ n k:ℂ)) atTop (𝓝 1))
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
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
      ∀ (d : ℕ) (low E₃ Em F₃ Fm : ℝ), 0≤low →
        (∀ r∈Icc a b, Summable (weighted 1 (envelope (first hab.le A r) (lower hab.le B r))) ∧
          (moment 1 (first hab.le A r) (lower hab.le B r))^2≤low) →
        (∀ r∈Icc a b, Spectrum 3 (first hab.le A r) (lower hab.le B r) (src hab.le f r) E₃ F₃) →
        (∀ r∈Icc a b, Spectrum (d+1) (first hab.le A r) (lower hab.le B r) (src hab.le f r) Em Fm) →
        ∀ i t, t∈Icc a b → Summable (smass (d+1) (slice hab.le (V i) t)) ∧
          c*normSq (d+1) (slice hab.le (V i) t) ≤ estimate a b c M G H low d E₃ Em F₃ Fm t := by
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
  refine ⟨z,vz,vt,vs,?_,?_⟩
  · intro i t
    exact SmoothGalerkinLimitJets.actual_spatial_smooth W u (fun n => (sm n).continuousOn) en i φ _ (converges i) t
  intro d low E₃ Em F₃ Fm hl lo th hi i t ht
  apply DifferentiatedGalerkinSharpTrace.pass hab.le u (fun n => (sm n).continuousOn) φ i (d+1) t ht _
    (converges i (fun _ => 1) 0 1 (by simp)) hc
  intro n
  exact finite (W n) d (σ n) (fun k _ => hs n k) _ _ _ (S n) (D n)
    hc hm hg hh hl (forms n) lo th hi (u n) (ini n) (ode n) t ht

#print axioms solution
#print axioms finite
#print axioms factor
end
end Schlafli.DifferentiatedGalerkinSobolev

