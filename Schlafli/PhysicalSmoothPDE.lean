import Schlafli.PhysicalInputJetTower
import Schlafli.SpatialJetSmooth

namespace Schlafli.PhysicalSmoothPDE
open Set PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open DifferentiatedGalerkinData SmoothGalerkinLimitJets SmoothGalerkinLimitDataJets SmoothGalerkinLimitSpectral
open SpatialJetSmooth
open scoped Topology ContDiff
noncomputable section

/-- Joint spacetime smoothness for the same physical solution of the original PDE.
All coefficient conditions refer solely to the original fields and their given
pure bounds. No hypothesis on space-time derivatives of the solution is used. -/
theorem smooth_of_physical_pde {a b : ℝ} (ab : a≤b)
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
    (P F : ℕ → ℝ) (data : ∀ m : ℕ, 0<m → ∀ t : Time a b,
      DataAt m (fun j i l => (A j i l).curry t) (fun i l => (B i l).curry t)
        (fun i => (f i).curry t) (P m) (F m))
    (aReg : ∀ j i l, ContDiffOn ℝ ∞ (lift ab (A j i l)) (region a b))
    (bReg : ∀ i l, ContDiffOn ℝ ∞ (lift ab (B i l)) (region a b))
    (fReg : ∀ i, ContDiffOn ℝ ∞ (lift ab (f i)) (region a b))
    (z : Index → Trace a b) (rapid : ∀ i, Rapid (fun k => z (i,k))) :
    let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
    let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
    (∀ i t, t∈Icc a b → HasDerivWithinAt (slice ab (V i)) (slice ab (Rhs A B f V D i) t) (Icc a b) t) →
    ∀ i, smooth ab ∞ (jets (fun k => z (i,k))) := by
  intro V D eqn
  let J (u : Slab a b) := jets (amplitudes u)
  have ja j i l := PhysicalInputJetTower.from_physical_field ab (A j i l)
    (fun m hm => ⟨P m,fun t => (data m hm t).firstOrder j i l⟩) (aReg j i l)
  have jb i l := PhysicalInputJetTower.from_physical_field ab (B i l)
    (fun m hm => ⟨P m,fun t => (data m hm t).orderZero i l⟩) (bReg i l)
  have jf i := PhysicalInputJetTower.from_physical_field ab (f i)
    (fun m hm => ⟨F m,fun t => (data m hm t).forcing i⟩) (fReg i)
  let U := fun (i : Comps) => jets (fun k => z (i,k))
  have a0 (j i l) : J (A j i l) [] = A j i l := (ja j i l).1
  have b0 (i l) : J (B i l) [] = B i l := (jb i l).1
  have f0 (i) : J (f i) [] = f i := (jf i).1
  have d0 (i j) : U i [j]=D j i := by simp [U,D,jets,symbol]
  exact joint_smooth ab (fun j i l => J (A j i l)) (fun i l => J (B i l)) (fun i => J (f i)) U
    (fun j i l => (ja j i l).2.1) (fun i l => (jb i l).2.1) (fun i => (jf i).2.1)
    (fun i => PhysicalInputJetTower.tower _ (series_jets _ (rapid i)))
    (fun j i l => (ja j i l).2.2) (fun i l => (jb i l).2.2) (fun i => (jf i).2.2)
    (fun i t ht => by
      simp only [a0,b0,f0,d0]
      exact (eqn i t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))

#print axioms smooth_of_physical_pde
end
end Schlafli.PhysicalSmoothPDE