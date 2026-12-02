import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.NormedSpace.Multilinear.Curry
import Mathlib.Analysis.Analytic.Composition

/-! Extension of bounded coefficient kernels to absolutely summable sequences.
The operator norm does not grow with the multilinear degree. -/
namespace Conformal49.CKSeries
noncomputable section
open scoped BigOperators ENNReal
open Finset
variable {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Seq (I E : Type*) [NormedAddCommGroup E] := lp (fun _ : I => E) 1

def entry (i : I) : Seq I E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun a => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun a => by
        simpa using lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) a i

theorem norm_hasSum (a : Seq I E) : HasSum (fun i => ‖a i‖) ‖a‖ := by
  simpa using lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) a

private theorem rect {J : Type*} {f : I → ℝ} {g : J → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) (pf : 0 ≤ f) (pg : 0 ≤ g) :
    HasSum (fun p : I × J => f p.1 * g p.2) (s*t) :=
  HasSum.mul hf hg (summable_mul_of_summable_norm
    (hf.summable.congr fun i => (Real.norm_of_nonneg (pf i)).symm)
    (hg.summable.congr fun i => (Real.norm_of_nonneg (pg i)).symm))

theorem product_norms {n : ℕ} (a : Fin n → Seq I E) :
    HasSum (fun j : Fin n → I => ∏ i, ‖a i (j i)‖) (∏ i, ‖a i‖) := by
  induction n with
  | zero =>
    simpa using (hasSum_fintype (fun j : Fin 0 → I => ∏ i, ‖a i (j i)‖))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    apply e.hasSum_iff.mp
    have h₀ := norm_hasSum (a 0)
    have h₁ := ih (fun i => a i.succ)
    have h : HasSum (fun p : I × (Fin n → I) =>
        ‖a 0 p.1‖ * ∏ i : Fin n, ‖a i.succ (p.2 i)‖) (‖a 0‖ * ∏ i : Fin n, ‖a i.succ‖) :=
      rect (f:=fun i : I => ‖a 0 i‖)
        (g:=fun j : Fin n → I => ∏ i : Fin n, ‖a i.succ (j i)‖) h₀ h₁
        (fun _ => norm_nonneg _) (fun _ => prod_nonneg fun _ _ => norm_nonneg _)
    rw [Fin.prod_univ_succ (fun i => ‖a i‖)]
    apply h.congr_fun
    intro p
    change (∏ i : Fin (n+1), ‖a i ((Fin.cons (α:=fun _ : Fin (n+1) => I) p.1 p.2) i)‖) = _
    rw [Fin.prod_univ_succ]; rfl

variable [CompleteSpace F]

private theorem kernel_summable {n : ℕ}
    (K : (Fin n → I) → E [×n]→L[ℝ] F) {B : ℝ} (hK : ∀ j, ‖K j‖ ≤ B)
    (a : Fin n → Seq I E) :
    Summable (fun j : Fin n → I => ‖K j (fun i => a i (j i))‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((product_norms a).mul_left B).summable
  intro j
  exact ((K j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK j) (by positivity))

/-- Sum a bounded multilinear kernel over all tuples of input indices. -/
def extend {n : ℕ} (K : (Fin n → I) → E [×n]→L[ℝ] F)
    (B : ℝ) (hK : ∀ j, ‖K j‖ ≤ B) : (Seq I E) [×n]→L[ℝ] F := by
  classical
  let Q (j : Fin n → I) : (Seq I E) [×n]→L[ℝ] F :=
    (K j).compContinuousLinearMap (fun i =>
      entry (j i))
  let L : MultilinearMap ℝ (fun _ : Fin n => Seq I E) F :=
    { toFun := fun a => ∑' j, Q j a
      map_update_add' := by
        intro _ a i b c
        simp only [ContinuousMultilinearMap.map_update_add]
        exact (kernel_summable K hK (Function.update a i b)).of_norm.tsum_add
          (kernel_summable K hK (Function.update a i c)).of_norm
      map_update_smul' := by
        intro _ a i r b
        simp only [ContinuousMultilinearMap.map_update_smul]
        exact (kernel_summable K hK (Function.update a i b)).of_norm.tsum_const_smul r }
  apply L.mkContinuous B
  intro a
  change ‖∑' j, K j (fun i => a i (j i))‖ ≤ _
  apply (norm_tsum_le_tsum_norm (kernel_summable K hK a)).trans
  rw [← ((product_norms a).mul_left B).tsum_eq]
  apply (kernel_summable K hK a).tsum_le_tsum _ ((product_norms a).mul_left B).summable
  intro j
  exact ((K j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK j) (by positivity))

theorem extend_apply {n : ℕ} (K : (Fin n → I) → E [×n]→L[ℝ] F)
    (B : ℝ) (hK : ∀ j, ‖K j‖ ≤ B) (a : Fin n → Seq I E) :
    extend K B hK a = ∑' j : Fin n → I, K j (fun i => a i (j i)) := rfl

theorem norm_extend_le {n : ℕ} (K : (Fin n → I) → E [×n]→L[ℝ] F)
    {B : ℝ} (hB : 0 ≤ B) (hK : ∀ j, ‖K j‖ ≤ B) : ‖extend K B hK‖ ≤ B := by
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro a
  rw [extend_apply]
  apply (norm_tsum_le_tsum_norm (kernel_summable K hK a)).trans
  rw [← ((product_norms a).mul_left B).tsum_eq]
  apply (kernel_summable K hK a).tsum_le_tsum _ ((product_norms a).mul_left B).summable
  intro j
  exact ((K j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK j) (by positivity))

theorem extend_single [DecidableEq I] {n : ℕ} (K : (Fin n → I) → E [×n]→L[ℝ] F)
    (B : ℝ) (hK : ∀ j, ‖K j‖ ≤ B) (j : Fin n → I) (v : Fin n → E) :
    extend K B hK (fun i => lp.single 1 (j i) (v i)) = K j v := by
  classical
  rw [extend_apply,tsum_eq_single j]
  · simp
  · intro k hk
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    exact (K k).map_coord_zero i (lp.single_apply_ne 1 _ _ hi)


theorem norm_entry (i : I) : ‖entry (E:=E) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simpa [entry] using lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) a i

def singleL [DecidableEq I] (i : I) : E →L[ℝ] Seq I E :=
  lp.singleContinuousLinearMap ℝ (fun _ : I => E) 1 i

theorem norm_singleL [DecidableEq I] (i : I) : ‖singleL (E:=E) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simpa only [one_mul] using (lp.norm_single (E:=fun _ : I => E) (by norm_num : 0 < (1:ℝ≥0∞)) i a).le

def extendLinear (K : I → E →L[ℝ] F) (B : ℝ) (hK : ∀ i, ‖K i‖ ≤ B) : Seq I E →L[ℝ] F :=
  (continuousMultilinearCurryFin1 ℝ (Seq I E) F) <|
    extend (fun j : Fin 1 → I => (continuousMultilinearCurryFin1 ℝ E F).symm (K (j 0))) B
      (fun j => by simpa using hK (j 0))

theorem extendLinear_single [DecidableEq I] (K : I → E →L[ℝ] F) (B : ℝ)
    (hK : ∀ i, ‖K i‖ ≤ B) (i : I) (a : E) :
    extendLinear K B hK (lp.single 1 i a) = K i a := by
  exact extend_single (fun j : Fin 1 → I => (continuousMultilinearCurryFin1 ℝ E F).symm (K (j 0)))
    B (fun k => by simpa using hK (k 0)) (fun _ : Fin 1 => i) (fun _ => a)

theorem linear_ext [DecidableEq I] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P Q : Seq I E →L[ℝ] G}
    (h : ∀ i v, P (lp.single 1 i v) = Q (lp.single 1 i v)) : P = Q := by
  apply lp.ext_continuousLinearMap (by simp : (1:ℝ≥0∞) ≠ ⊤)
  intro i
  exact ContinuousLinearMap.ext (h i)

theorem multi_ext [DecidableEq I] {n : ℕ} {P Q : (Seq I E) [×n]→L[ℝ] F}
    (h : ∀ (j : Fin n → I) (v : Fin n → E), P (fun i => lp.single 1 (j i) (v i)) =
      Q (fun i => lp.single 1 (j i) (v i))) : P = Q := by
  induction n with
  | zero =>
    ext v
    convert h Fin.elim0 Fin.elim0 using 2 <;> exact Subsingleton.elim _ _
  | succ n ih =>
    apply (continuousMultilinearCurryLeftEquiv ℝ _ _).injective
    apply linear_ext
    intro j v
    apply ih
    intro k w
    simpa only [continuousMultilinearCurryLeftEquiv_apply] using
      (show P (Fin.cons (lp.single 1 j v) (fun i => lp.single 1 (k i) (w i))) =
          Q (Fin.cons (lp.single 1 j v) (fun i => lp.single 1 (k i) (w i))) from by
        convert h (Fin.cons j k) (Fin.cons v w) using 2 <;>
          funext i <;> exact Fin.cases rfl (fun _ => rfl) i)

end
end Conformal49.CKSeries

