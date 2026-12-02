import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Normalized monomials B_m = (|m|! / m!) X^m. Differentiation in any
occupied coordinate has the same factor |m|. Products of the B_m have a
structure constant at most one. -/
namespace Conformal49.CKSeries
noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Index (ι : Type*) := ι → ℕ

def degree (m : Index ι) := ∑ i, m i
def weight (m : Index ι) : ℝ := Nat.multinomial univ m
def axis (i : ι) : Index ι := Pi.single i 1
def raw (m : Index ι) (p : ι → ℝ) := ∏ i, (p i)^(m i)
def monomial (m : Index ι) (p : ι → ℝ) := weight m * raw m p

theorem weight_pos (m : Index ι) : 0 < weight m := by
  unfold weight
  exact_mod_cast (Nat.multinomial_pos (s:=univ) (f:=m))

@[simp] theorem degree_zero : degree (0 : Index ι) = 0 := by simp [degree]
@[simp] theorem degree_add (m k : Index ι) : degree (m+k) = degree m + degree k := by
  simp [degree, sum_add_distrib]
@[simp] theorem degree_axis (i : ι) : degree (axis i) = 1 := by
  simp [degree,axis,Pi.single_apply,eq_comm]
@[simp] theorem weight_zero : weight (0 : Index ι) = 1 := by
  simp [weight,Nat.multinomial]
@[simp] theorem raw_zero (p : ι → ℝ) : raw 0 p = 1 := by simp [raw]
@[simp] theorem raw_axis (i : ι) (p : ι → ℝ) : raw (axis i) p = p i := by
  classical
  rw [raw,Finset.prod_eq_single i]
  · simp [axis]
  · intro j _ hj; simp [axis,Pi.single_eq_of_ne hj]
  · simp
theorem raw_add (m k : Index ι) (p : ι → ℝ) : raw (m+k) p = raw m p * raw k p := by
  simp [raw,pow_add,Finset.prod_mul_distrib]

private theorem choose_pair (m n i j : ℕ) :
    m.choose i * n.choose j ≤ (m+n).choose (i+j) := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp
  | succ m ih =>
    cases i with
    | zero =>
      simpa using (Nat.choose_le_choose j (show n ≤ m+1+n by omega))
    | succ i =>
      rw [Nat.choose_succ_succ,add_mul,show m+1+n = m+n+1 by omega,
        show i+1+j = i+j+1 by omega,Nat.choose_succ_succ]
      exact add_le_add (ih i) (by simpa [Nat.succ_add] using ih (i+1))

private theorem wprod (s : Finset ι) (m k : Index ι) :
    Nat.multinomial s m * Nat.multinomial s k ≤ Nat.multinomial s (m+k) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Nat.multinomial_insert hi, Nat.multinomial_insert hi, Nat.multinomial_insert hi]
    have h := choose_pair (m i + ∑ j ∈ s, m j) (k i + ∑ j ∈ s, k j) (m i) (k i)
    rw [Pi.add_apply,show (∑ j ∈ s, (m+k) j) = (∑ j ∈ s,m j) + ∑ j ∈ s,k j by
      simp [sum_add_distrib]]
    convert Nat.mul_le_mul h ih using 1 <;> ring_nf

theorem weight_mul_le (m k : Index ι) : weight m * weight k ≤ weight (m+k) := by
  unfold weight
  exact_mod_cast wprod univ m k

theorem weight_sum {n : ℕ} (m : Fin n → Index ι) :
    (∏ i, weight (m i)) ≤ weight (∑ i, m i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    exact (mul_le_mul_of_nonneg_left (ih _) (weight_pos _).le).trans (weight_mul_le _ _)

theorem weight_step (m : Index ι) (i : ι) :
    weight (m+axis i) * (m i + 1 : ℕ) = (degree m + 1 : ℕ) * weight m := by
  let P := ∏ j ∈ univ.erase i, (m j).factorial
  have hP : 0 < P := prod_pos fun j _ => Nat.factorial_pos _
  have h (a : Index ι) := Nat.multinomial_spec (s:=univ) (f:=a)
  have h₀ := h m
  have h₁ := h (m+axis i)
  have e₀ : (∏ j, (m j).factorial) = P * (m i).factorial :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have e₁ : (∏ j, ((m+axis i) j).factorial) = P * ((m i)+1).factorial := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun j hj => by
        simp [axis,Pi.single_eq_of_ne (mem_erase.mp hj).1]
    · simp [axis]
  change _ = (degree m).factorial at h₀
  change _ = (degree (m+axis i)).factorial at h₁
  rw [e₀] at h₀
  rw [e₁,degree_add,degree_axis,Nat.factorial_succ,Nat.factorial_succ] at h₁
  have hnat : Nat.multinomial univ (m+axis i) * (m i+1) =
      (degree m+1) * Nat.multinomial univ m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP (Nat.factorial_pos (m i)))
    calc
      _ = P * ((m i + 1) * (m i).factorial) * Nat.multinomial univ (m+axis i) := by ring
      _ = _ := h₁
      _ = _ := by rw [← h₀]; ring
  unfold weight
  exact_mod_cast hnat

theorem weight_le_card_pow (m : Index ι) : weight m ≤ (Fintype.card ι : ℝ)^(degree m) := by
  classical
  have e := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun _ => (1:ℝ)) (degree m)
  have hm : m ∈ Finset.piAntidiag (univ : Finset ι) (degree m) := by
    simp [Finset.mem_piAntidiag,degree]
  have h := single_le_sum (f:=fun k : Index ι => (Nat.multinomial univ k : ℝ) *
    ∏ i ∈ (univ : Finset ι), (1:ℝ)^(k i)) (fun j _ => by positivity) hm
  rw [← e] at h
  simpa [weight] using h


/-- Scalar monomial along a coordinate line. -/
theorem raw_line (m : Index ι) (p : ι → ℝ) (i : ι) (s : ℝ) :
    raw m (p + s • (Pi.single i 1 : ι → ℝ)) =
      (∏ j ∈ univ.erase i, p j ^ m j) * (p i + s)^m i := by
  rw [raw, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [Pi.single_eq_of_ne (mem_erase.mp hj).1]
  · simp

theorem monomial_step_deriv (m : Index ι) (i : ι) (p : ι → ℝ) :
    HasDerivAt (fun s : ℝ => monomial (m+axis i) (p+s • (Pi.single i 1 : ι → ℝ)))
      ((degree m + 1 : ℕ) * monomial m p) 0 := by
  let E := ∏ j ∈ univ.erase i, p j ^ m j
  have hE : (∏ j ∈ univ.erase i, p j ^ (m+axis i) j) = E := by
    apply prod_congr rfl
    intro j hj
    simp [axis,Pi.single_eq_of_ne (mem_erase.mp hj).1]
  have e := weight_step m i
  have hd : HasDerivAt (fun s : ℝ => p i + s) 1 0 := (hasDerivAt_id (0:ℝ)).const_add _
  have D := (hd.pow (m i+1)).const_mul
    (weight (m+axis i)*E)
  have hraw : raw m p = E * p i ^ m i := (prod_erase_mul _ _ (mem_univ i)).symm
  convert D using 1
  · funext s
    rw [monomial,raw_line,hE]
    simp only [Pi.add_apply,axis,Pi.single_eq_same,mul_assoc]
  · simp only [id_eq,add_zero,Nat.succ_sub_one,mul_one]
    rw [monomial,hraw,← mul_assoc _ (weight m),← e]
    ring

theorem monomial_absent_deriv (m : Index ι) (i : ι) (p : ι → ℝ) (h : m i = 0) :
    HasDerivAt (fun s : ℝ => monomial m (p+s • (Pi.single i 1 : ι → ℝ))) 0 0 := by
  simp only [monomial,raw_line,h,pow_zero,mul_one]
  exact hasDerivAt_const _ _

/-- A choice of one coordinate per slot, with exactly the prescribed multiplicities. -/
def slots {n : ℕ} (m : Index ι) (h : degree m = n) : Fin n ≃ (Σ i, Fin (m i)) :=
  Fintype.equivOfCardEq (by simpa [degree,Fintype.card_sigma] using h.symm)

def monomialForm {n : ℕ} (m : Index ι) (h : degree m = n) :
    (ι → ℝ) [×n]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) ((slots m h j).1))

theorem monomialForm_apply {n : ℕ} (m : Index ι) (h : degree m = n) (p : ι → ℝ) :
    monomialForm m h (fun _ => p) = raw m p := by
  change (∏ j : Fin n, p (slots m h j).1) = _
  rw [Equiv.prod_comp (slots m h) (fun z : Σ i, Fin (m i) => p z.1),Fintype.prod_sigma]
  simp [raw]

theorem norm_monomialForm {n : ℕ} (m : Index ι) (h : degree m = n) :
    ‖monomialForm m h‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  change ‖∏ j, v j (slots m h j).1‖ ≤ _
  rw [Real.norm_eq_abs,abs_prod,one_mul]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => norm_le_pi_norm (v i) (slots m h i).1

end
end Conformal49.CKSeries

