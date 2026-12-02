import Schlafli.DifferentiatedGalerkinMixedEquation
import Schlafli.PhysicalInputJetTower

namespace Schlafli.DifferentiatedGalerkinMixedGrowth
open Set Filter PhysicalGalerkin SpatialJetCalculus SpatialJetSmooth SmoothGalerkinLimit SmoothGalerkinLimitPDE
open DifferentiatedGalerkinMixedWords DifferentiatedGalerkinMixedEquation SmoothGalerkinLimitJets
open DifferentiatedGalerkinData SmoothGalerkinLimitDataJets SmoothGalerkinLimitSpectral
open scoped Topology ContDiff
noncomputable section

/-- Each C depends on the derivative indices alone, uniformly over the stage,
time in the open strip and both space coordinates. -/
def Bound {I : Type*} (T h : I → ℝ) (a b : ℝ) (w : ℕ) (g : I → ℝ×ℝ → ℝ → ℂ) :=
  ∃ C : ℝ, 0≤C ∧ ∀ n x t, t∈Ioo a b → ‖g n x t‖≤C*(T n)^w*h n

theorem stages {a b : ℝ} (ab : a≤b) {I : Type*} (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (A : I → Fin 2 → Comps → Comps → Family a b) (B : I → Comps → Comps → Family a b)
    (f U : I → Comps → Family a b)
    (eqn : ∀ n q i s x t, t∈Ioo a b → jet ab x q (U n i s) t =
      value ab x (A n) (B n) (f n) (U n) (iterate q (.state i s)) t)
    (ca : ∀ q e s, Bound T (fun _ => 1) a b (q+s.length)
      (fun n x => jet ab x q (ent (A n) (B n) e s)))
    (cf : ∀ q i s, Bound T h a b (q+s.length) (fun n x => jet ab x q (f n i s)))
    (cu : ∀ i (s : Word), Bound T h a b s.length (fun n x => axis ab x (U n i s)))
    (q : ℕ) (i : Comps) (s : Word) :
    Bound T h a b (q+s.length) (fun n x => jet ab x q (U n i s)) := by
  let Obs := I × (ℝ×ℝ) × {t : ℝ // t∈Ioo a b}
  let α := fun (v : Obs) q e s => jet ab v.2.1 q (ent (A v.1) (B v.1) e s) v.2.2.val
  let φ := fun (v : Obs) q i s => jet ab v.2.1 q (f v.1 i s) v.2.2.val
  let υ := fun (v : Obs) i s => axis ab v.2.1 (U v.1 i s) v.2.2.val
  obtain ⟨C,pos,bound⟩ := growth (I:=Obs) (fun v => T v.1) (fun v => h v.1)
    (fun v => ht v.1) (fun v => hh v.1) α φ υ (fun q e s => by
      obtain ⟨D,d,step⟩ := ca q e s
      exact ⟨D,d,fun v => by simpa [α] using step v.1 v.2.1 v.2.2.val v.2.2.property⟩)
    (fun q i s => by obtain ⟨D,d,step⟩ := cf q i s; exact ⟨D,d,fun v => step _ _ _ v.2.2.property⟩)
    (fun i s => by obtain ⟨D,d,step⟩ := cu i s; exact ⟨D,d,fun v => step _ _ _ v.2.2.property⟩)
    (iterate q (.state i s))
  refine ⟨C,pos,fun n x t ht' => ?_⟩
  change ‖jet ab x q (U n i s) t‖ ≤ _
  rw [eqn n q i s x t ht']
  apply (bound (n,x,⟨t,ht'⟩)).trans
  apply mul_le_mul_of_nonneg_right _ (hh n)
  apply mul_le_mul_of_nonneg_left _ pos
  apply pow_le_pow_right₀ (ht n)
  simpa [weight,Nat.add_comm] using weight_iterate q (.state i s)

def raw {a b : ℝ} (v : Slab a b) := jets (amplitudes v)

theorem physical {a b : ℝ} (ab : a≤b) (A : Fin 2 → Comps → Comps → Slab a b)
    (B : Comps → Comps → Slab a b) (f : Comps → Slab a b) (z : Index → Trace a b)
    (P F : ℕ → ℝ) (data : ∀ m : ℕ, 0<m → ∀ t : Time a b,
      DataAt m (fun j i l => (A j i l).curry t) (fun i l => (B i l).curry t)
        (fun i => (f i).curry t) (P m) (F m))
    (aR : ∀ j i l, ContDiffOn ℝ ∞ (lift ab (A j i l)) (region a b))
    (bR : ∀ i l, ContDiffOn ℝ ∞ (lift ab (B i l)) (region a b))
    (fR : ∀ i, ContDiffOn ℝ ∞ (lift ab (f i)) (region a b))
    (rapid : ∀ i, Rapid (fun k => z (i,k)))
    (eqn : ∀ i t, t∈Icc a b → HasDerivWithinAt
      (slice ab (field (fun k => z (i,k)) (fun _ => 1)))
      (slice ab (SmoothGalerkinLimitSolution.Rhs A B f (fun l => field (fun k => z (l,k)) (fun _ => 1))
        (fun j l => field (fun k => z (l,k)) (fun k => mult k j)) i) t) (Icc a b) t)
    (q : ℕ) (i : Comps) (s : Word) (x : ℝ×ℝ) (t : ℝ) (ht : t∈Ioo a b) :
    jet ab x q (jets (fun k => z (i,k)) s) t =
    value ab x (fun j k l => raw (A j k l)) (fun k l => raw (B k l)) (fun k => raw (f k))
      (fun l => jets (fun k => z (l,k))) (iterate q (.state i s)) t := by
  have ja j i l := PhysicalInputJetTower.from_physical_field ab (A j i l)
    (fun m hm => ⟨P m,fun t => (data m hm t).firstOrder j i l⟩) (aR j i l)
  have jb i l := PhysicalInputJetTower.from_physical_field ab (B i l)
    (fun m hm => ⟨P m,fun t => (data m hm t).orderZero i l⟩) (bR i l)
  have jf i := PhysicalInputJetTower.from_physical_field ab (f i)
    (fun m hm => ⟨F m,fun t => (data m hm t).forcing i⟩) (fR i)
  apply eliminate ab x _ _ _ _ (fun j i l => (ja j i l).2.1) (fun i l => (jb i l).2.1)
    (fun i => (jf i).2.1) (fun i => PhysicalInputJetTower.tower _ (series_jets _ (rapid i)))
    (fun j i l => (ja j i l).2.2) (fun i l => (jb i l).2.2) (fun i => (jf i).2.2) _ q i s t ht
  intro i r hr
  rw [rhs_base]
  have ds (j l) : jets (fun k => z (l,k)) [j]=field (fun k => z (l,k)) (fun k => mult k j) := by simp [jets,symbol]
  simp only [raw,(fun j i l => (ja j i l).1),(fun i l => (jb i l).1),(fun i => (jf i).1),ds]
  exact (eqn i r ⟨hr.1.le,hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)

#print axioms stages
#print axioms physical
end
end Schlafli.DifferentiatedGalerkinMixedGrowth
