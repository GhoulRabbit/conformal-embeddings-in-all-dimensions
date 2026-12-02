import Schlafli.SmoothGalerkinLimitSpectral

namespace Schlafli.SmoothGalerkinLimitJetTime
open Set Filter UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitJets SmoothGalerkinLimitRhs SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open DifferentiatedGalerkinTame SmoothGalerkinLimitSpectral
open scoped Topology
noncomputable section

theorem growth_rho (k : Mode) : growth k ≤ rho k := by
  simp only [growth,rho,Fin.sum_univ_two,Nat.cast_add,Nat.cast_one,Nat.cast_max,Int.cast_natAbs,Int.cast_abs]
  apply add_le_add_left
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- Time differentiation of the genuine mixed spatial partial of the physical solution.
The spatial derivative on the right acts on the entire variable-coefficient PDE. -/
theorem jet_time {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Slab a b)
    (B : Comps → Comps → Slab a b) (f : Comps → Slab a b) (z : Index → Trace a b)
    (hA : ∀ p j d i l, Tower j p (A d i l)) (hB : ∀ p j i l, Tower j p (B i l))
    (hf : ∀ p j i, Tower j p (f i)) (hz : ∀ i, HasJets (fun k => z (i,k)))
    (rapid : ∀ i, Rapid (fun k => z (i,k))) :
    let V := fun i => jets (fun k => z (i,k)) []
    let D := fun d i => jets (fun k => z (i,k)) [d]
    (∀ i t, t∈Icc a b → HasDerivWithinAt (slice ab (V i)) (slice ab (Rhs A B f V D i) t) (Icc a b) t) →
    ∀ (s : List (Fin 2)) i t, t∈Ioo a b →
      HasDerivAt (slice ab (jets (fun k => z (i,k)) s))
        (PhysicalTimeMultipliers.applySymbol (symbol s) (slice ab (Rhs A B f V D i) t)) t := by
  intro V D h s i t ht
  have hq : 0≤(2*Real.pi)^s.length := by positivity
  have dom (k : Mode) : ‖symbol s k‖ ≤ (2*Real.pi)^s.length * rho k^s.length :=
    (growth_symbol s k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (growth_pos _).le (growth_rho k) _) hq)
  obtain ⟨R,_,rr⟩ := rhs_all_bounds ab A B f z hA hB hf hz (s.length+3) i
  have zeroTower (j : Fin 2) : Tower j (s.length+3) (V i) := by
    simpa only [one_smul] using jets_tower _ (hz i) j (s.length+3) [] 1
  obtain ⟨C,_,cc⟩ := bound ab (s.length+3) (V i) zeroTower
  have d := PhysicalTimeMultipliers.time_derivative _ _ _ s.length hq dom
    (fun r hr => (h i r ⟨hr.1.le,hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (fun r hr => rr r ⟨hr.1.le,hr.2.le⟩) ht (cc t ⟨ht.1.le,ht.2.le⟩) t ht
  have eqn (r : ℝ) : PhysicalTimeMultipliers.applySymbol (symbol s) (slice ab (V i) r)
      = slice ab (jets (fun k => z (i,k)) s) r :=
    multiplier_eq _ (rapid i) (symbol s) s.length hq (growth_symbol s) (projIcc a b ab r)
  simpa only [eqn] using d

#print axioms jet_time
end
end Schlafli.SmoothGalerkinLimitJetTime