import Schlafli.SpatialJetSmooth
import Mathlib.LinearAlgebra.Multilinear.Basic

namespace Schlafli.CoordinateMultilinearNorm
open SpatialJetSmooth
open scoped BigOperators
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def axis : Fin 3 → P := ![(1,(0,0)),(0,(1,0)),(0,(0,1))]
def coord (v : P) : Fin 3 → ℝ := ![v.1,v.2.1,v.2.2]

theorem expand (x : P) : (∑ i : Fin 3, coord x i • axis i) = x := by
  simp [Fin.sum_univ_succ,axis,coord,Prod.smul_mk,Prod.mk_add_mk]

theorem coord_le (x : P) (j : Fin 3) : ‖coord x j‖ ≤ ‖x‖ := by
  fin_cases j
  · exact norm_fst_le x
  · exact (norm_fst_le x.2).trans (norm_snd_le x)
  · exact (norm_snd_le x.2).trans (norm_snd_le x)

/-- In physical time and the two space directions every multilinear operator
is bounded by the sum over its 3^n coordinate entries. No symmetry assumption
or spatial versus temporal choice affects this bound. -/
theorem basis_bound {n : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => P) F) :
    ‖L‖ ≤ ∑ w : Fin n → Fin 3, ‖L (fun i => axis (w i))‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have expand' : L v = ∑ w : Fin n → Fin 3,
       (∏ i, coord (v i) (w i)) • L (fun i => axis (w i)) := by
    calc
      _ = L.toMultilinearMap (fun i => ∑ j : Fin 3, coord (v i) j • axis j) := by
        simp only [expand]; rfl
      _ = ∑ w : Fin n → Fin 3, L.toMultilinearMap (fun i => coord (v i) (w i) • axis (w i)) :=
        L.toMultilinearMap.map_sum (fun i (j : Fin 3) => coord (v i) j • axis j)
      _ = _ := Finset.sum_congr rfl fun w _ => L.toMultilinearMap.map_smul_univ _ _
  rw [expand',Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro w _
  rw [norm_smul,norm_prod,mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => coord_le (v i) (w i))) (norm_nonneg _)

theorem uniform_bound {n : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => P) F)
    {C : ℝ} (h : ∀ w : Fin n → Fin 3, ‖L (fun i => axis (w i))‖ ≤ C) :
    ‖L‖ ≤ (3:ℝ)^n * C := by
  refine (basis_bound L).trans ((Finset.sum_le_sum (fun w _ => h w)).trans_eq ?_)
  simp

#print axioms basis_bound
end
end Schlafli.CoordinateMultilinearNorm
