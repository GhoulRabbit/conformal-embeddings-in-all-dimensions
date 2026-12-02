import Schlafli.DifferentiatedGalerkinTrace
import Schlafli.SmoothGalerkinLimitSolution

namespace Schlafli.DifferentiatedGalerkinLimit
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FilteredEvolution
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open DifferentiatedGalerkinTrace
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

def first {a b : ℝ} (h : a≤b) (A : Fin 2 → Comps → Comps → Slab a b) (t : ℝ) :
    Fin 2 → Block := fun j p q => slice h (A j p q) t
def lower {a b : ℝ} (h : a≤b) (B : Comps → Comps → Slab a b) (t : ℝ) : Block := fun p q => slice h (B p q) t
def src {a b : ℝ} (h : a≤b) (f : Comps → Slab a b) (t : ℝ) (i : Comps) := slice h (f i) t

/-- A classical zero-data solution of the actual physical three-component PDE on the closed
strip. Every polynomially bounded spatial multiplier of the same solution satisfies the displayed
quantitative high/low estimate. No finite or infinite solution, compactness, or uniform estimates
of Galerkin solutions are assumptions of this statement. -/
theorem physical_solution {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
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
      DataAt m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) :
    ∃ z : Index → Trace a b,
      let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      ∀ i (q : Mode → ℂ) (s : ℕ) (Q : ℝ), 0≤Q → (∀ k, ‖q k‖≤Q*growth k^s) →
      ∀ (t : Time a b) (x : Space), c*‖field (fun k => z (i,k)) q (t,x)‖^2 ≤
        (Q*SmoothGalerkinLimitTrials.radius)^2 * bound a b c M G H P F (s+2) t := by
  obtain ⟨u,ini,sm,ode,en⟩ := DifferentiatedGalerkinFamily.family hab W σ (fun n k _ => hs n k)
    (first hab.le A) (lower hab.le B) (src hab.le f) ha hb hf S D hc hm hg hh forms P F data
  have eqn (n r) (hr : r∈Icc a b) : HasDerivWithinAt (u n)
      (fun i => (σ n i.2.val:ℂ)*coeff i.2.val (slabRhs hab.le A B f (damp (σ n) (u n r)) r i.1)) (Icc a b) r := by
    simpa only [velocity,force,src,first,lower,slabRhs,map_add,mul_add,Pi.add_def] using ode n r hr
  have init (i : Comps) : Tendsto (fun n => synth (u n a) i) atTop (𝓝 0) := by
    have z (n : ℕ) : synth (u n a) i = 0 := by
      ext x; simp [synth,ini,ContinuousMap.sum_apply]
    simpa only [z] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:Field)) atTop (𝓝 0))
  obtain ⟨φ,_,z,vz,vt,vs,converges⟩ := classical_limit hab.le W σ hs off approx A B f u
    (fun n => (sm n).continuousOn) eqn (fun _ => 0) init en
  refine ⟨z,vz,vt,vs,?_⟩
  intro i q s Q hQ hq t x
  apply DifferentiatedGalerkinTrace.pass_bound u (fun n => (sm n).continuousOn) φ i q s hQ hc.le hq t x _ (converges i q s Q hq)
  intro n
  exact trajectory (W n) (s+2) (σ n) (fun k _ => hs n k) _ _ _ (S n) (D n)
    hc hm hg hh (forms n) P F data (u n) (ini n) (ode n) t t.property

#print axioms physical_solution
end
end Schlafli.DifferentiatedGalerkinLimit

