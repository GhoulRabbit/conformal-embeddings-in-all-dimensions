import Schlafli.CharacteristicRegularity
import Mathlib.Data.List.Perm.Basic
import Schlafli.FourReindexVerified0
import Schlafli.FourReindexVerified1
import Schlafli.FourReindexPieces2
import Schlafli.FourReindexPieces3

namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem exchange {A B C : Type*} (as : List A) (bs : List B) (f : A → B → List C) :
    (as.flatMap fun a => bs.flatMap (f a)).Perm (bs.flatMap fun b => as.flatMap (f · b)) := by
  induction as with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (List.flatMap_append_perm bs _ _)

private theorem map_filter {A B C : Type*} (l : List A) (g : A → Option B) (f : B → C) :
    (l.filterMap g).map f = l.flatMap (fun a => (g a).toList.map f) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hv : g a <;> simp [List.filterMap_cons,hv,ih]

private theorem groupSparse :
    sparse.Perm (vars.flatMap fun i => p.flatMap (leftRow i)) := by
  have expand : sparse = (exponents 9).flatMap (fun r => vars.flatMap
      (fun i => p.flatMap (fun ec => sparseCell i ec r))) := by
    unfold sparse
    apply congrArg (List.flatMap · (exponents 9))
    funext r
    unfold coeffs
    rw [List.map_flatMap]
    apply congrArg (List.flatMap · vars)
    funext i
    exact map_filter _ _ _
  rw [expand]
  refine (exchange _ _ _).trans ?_
  apply List.Perm.flatMap_left
  intro i _
  exact exchange _ _ _

private theorem groupDense :
    dense.Perm (vars.flatMap fun i => p.flatMap (rightRow i)) := by
  unfold dense
  apply List.Perm.flatMap_left
  intro i _
  have expand : (slots i).flatMap (fun fm => (cubicTerms i).map (fun (e,c) =>
        (starts[i]!+fm.2,plusM e fm.1,c))) =
      (slots i).flatMap (fun fm => p.flatMap (fun ec => denseCell i ec fm)) := by
    apply congrArg (List.flatMap · (slots i))
    funext fm
    exact map_filter _ _ _
  exact (List.Perm.of_eq expand).trans (exchange _ _ _)

theorem from_rows (h : ∀ i ∈ vars, ∀ t ∈ p, leftRow i t = rightRow i t) : sparse.Perm dense := by
  refine groupSparse.trans ((List.Perm.flatMap_left _ ?_).trans groupDense.symm)
  intro i hi
  exact List.Perm.flatMap_left _ fun t ht => List.Perm.of_eq (h i hi t ht)

theorem sparse_dense_perm : sparse.Perm dense := by
  apply from_rows
  intro i hi t ht
  have rows : p.all (rowCheck i) = true := by
    simp [vars] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact all_0
    · exact all_1
    · exact all_2
    · exact all_3
  exact eq_of_beq (List.all_eq_true.mp rows t ht)

theorem four_common_zero {K : Type*} [Field K] [CharZero K] (x : Point K)
    (h : ∀ i ∈ vars, formalPartial x i = 0) : x = 0 :=
  common_zero sparse_dense_perm x h

theorem nonzero_coordinate_derivative (x : Point ℝ) (hx : x ≠ 0) :
    ∃ i : Fin 4, deriv (fun t => quarticValue (coordLine x i t)) (x i) ≠ 0 :=
  nonzero_gradient sparse_dense_perm x hx

#print axioms sparse_dense_perm
#print axioms four_common_zero
#print axioms nonzero_coordinate_derivative

end Schlafli.Characteristic.Reindex
