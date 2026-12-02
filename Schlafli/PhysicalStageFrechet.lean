import Schlafli.DirectionalSlabJets
import Schlafli.CoordinateFrechetWords
import Schlafli.DifferentiatedGalerkinMixedGrowth

namespace Schlafli.PhysicalStageFrechet
open Set SpatialJetSmooth SpatialJetCalculus DifferentiatedGalerkinMixedEquation
open CoordinateMultilinearNorm CoordinateFrechetWords
open scoped ContDiff BigOperators
noncomputable section

/-- From the quantitative mixed estimates on one and the same periodic
solution to its full real Fréchet derivative on the physical chart. The
finite direction-dependent constants are summed before choosing a stage. -/
theorem bound {I : Type*} {a b : ℝ} (ab : a≤b) (U : I → Family a b)
    (tower : ∀ i, Tower (U i)) (sm : ∀ i, smooth ab ∞ (U i))
    (T h : I → ℝ)
    (mixed : ∀ q s, DifferentiatedGalerkinMixedGrowth.Bound T h a b (q+s.length)
       (fun i x => jet ab x q (U i s))) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, p ∈ region a b →
      ‖iteratedFDeriv ℝ j (lift ab (U i [])) p‖ ≤ C*(T i)^j*h i := by
  classical
  choose A hA upper using mixed
  let index (w : Fin j → Fin 3) := List.ofFn w
  let term (w : Fin j → Fin 3) := A ((index w).count 0) (DirectionalJetWords.spatial (index w))
  refine ⟨∑ w, term w,Finset.sum_nonneg (fun _ _ => hA _ _),fun i p hp => ?_⟩
  obtain ⟨t,x⟩ := p
  apply (basis_bound (iteratedFDeriv ℝ j (lift ab (U i [])) (t,x))).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  have align : (index w).map DirectionalJetWords.axis = List.ofFn (fun l => CoordinateMultilinearNorm.axis (w l)) := by
    dsimp [index]; rw [List.map_ofFn]; rfl
  have ent := CoordinateFrechetWords.entries (isOpen_Ioo.prod isOpen_univ) (sm i []) j
    (fun l => CoordinateMultilinearNorm.axis (w l)) (t,x) hp
  rw [← ent,← align,DirectionalSlabJets.arbitrary ab (U i) (tower i) (sm i) _ x t hp.1]
  have z := upper ((index w).count 0) (DirectionalJetWords.spatial (index w)) i x t hp.1
  rw [DirectionalJetWords.time_space_length,List.length_ofFn] at z
  exact z

#print axioms bound
end
end Schlafli.PhysicalStageFrechet
