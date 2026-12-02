import Schlafli.FourierSchur
import Schlafli.FourierShifts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Schlafli.CutoffCommutator
noncomputable section
abbrev Freq := ℤ × ℤ
def coord (k : Freq) : ℝ × ℝ := (k.1,k.2)
def weight (k : Freq) : ℝ := 1+‖coord k‖
private theorem weight_pos (k : Freq) : 0 < weight k := by
  dsimp [weight]; positivity
private theorem coord_sub (k m : Freq) : coord (k-m)=coord k-coord m := by
  ext <;> simp [coord]
private theorem radial (k : Freq) : ‖coord k‖ = ((max k.1.natAbs k.2.natAbs : ℕ):ℝ) := by
  simp [coord,Prod.norm_def,Real.norm_eq_abs,Nat.cast_max,Int.cast_natAbs]
private theorem absorb (k : Freq) :
    ‖coord k‖ * FourierSchur.latticeWeight 4 k ≤ FourierSchur.latticeWeight 3 k := by
  rw [radial]; unfold FourierSchur.latticeWeight
  let x : ℝ := ((max k.1.natAbs k.2.natAbs : ℕ):ℝ)
  change x*(1/(1+x)^4) ≤ 1/(1+x)^3
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hp : 0 < 1+x := by linarith
  rw [mul_one_div,div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  nlinarith only [pow_pos hp 3]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Actual input-weighted matrix of the commutator with a Fourier cutoff.
The constant is independent of N and both finite frequency windows. -/
theorem uniform_cutoff (φ : ℝ × ℝ → ℝ) {L C N : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (lip : ∀ x y, |φ x-φ y| ≤ L*‖x-y‖) (range : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1)
    (support : ∀ x, 2 ≤ ‖x‖ → φ x=0) (S T : Finset Freq)
    (K : Freq → Freq → E →L[ℂ] F)
    (decay : ∀ m ∈ T, ∀ k ∈ S, ‖K m k‖ ≤ C*FourierSchur.latticeWeight 4 (m-k))
    (u : Freq → E) :
    ∑ m ∈ T, ‖∑ k ∈ S, ((φ (N⁻¹ • coord k)-φ (N⁻¹ • coord m):ℝ):ℂ) • (K m k) (u k)‖^2 ≤
      ((3*L+1)*C * ∑' j, FourierSchur.latticeWeight 3 j)^2 *
        ∑ k ∈ S, (‖u k‖ / weight k)^2 := by
  let d (m k : Freq) := φ (N⁻¹ • coord k)-φ (N⁻¹ • coord m)
  let W (m k : Freq) : E →L[ℂ] F := ((weight k*d m k:ℝ):ℂ) • K m k
  let v (k : Freq) := (((weight k)⁻¹:ℝ):ℂ) • u k
  have normW (m : Freq) (hm : m ∈ T) (k : Freq) (hk : k ∈ S) :
      ‖W m k‖ ≤ ((3*L+1)*C)*FourierSchur.latticeWeight 3 (m-k) := by
    have shift := FourierShifts.cutoff_shift φ hL hN lip range support (coord k) (coord m)
    rw [norm_sub_rev,← coord_sub] at shift
    change weight k*|d m k| ≤ (3*L+1)*‖coord (m-k)‖ at shift
    dsimp only [W]
    rw [norm_smul ((weight k*d m k:ℝ):ℂ) (K m k),Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (weight_pos k)]
    calc
      _ ≤ ((3*L+1)*‖coord (m-k)‖)*(C*FourierSchur.latticeWeight 4 (m-k)) :=
        mul_le_mul shift (decay m hm k hk) (norm_nonneg _)
          (mul_nonneg (by linarith) (norm_nonneg _))
      _ = ((3*L+1)*C)*(‖coord (m-k)‖*FourierSchur.latticeWeight 4 (m-k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb _) (mul_nonneg (by linarith) hC)
  have cell (m k : Freq) : W m k (v k) = ((d m k:ℝ):ℂ) • (K m k) (u k) := by
    simp only [W,v,ContinuousLinearMap.smul_apply,map_smul,smul_smul,← Complex.ofReal_mul]
    congr 2
    field_simp [(weight_pos k).ne']
  have nv (k : Freq) : ‖v k‖ = ‖u k‖/weight k := by
    simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos k),div_eq_mul_inv,mul_comm]
  have bound := FourierSchur.polynomial_lattice_l2 (by decide : 3 ≤ 3)
    (mul_nonneg (by linarith : 0 ≤ 3*L+1) hC) S T W normW v
  simpa only [cell,nv,d] using bound

#print axioms uniform_cutoff

section Energy
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
abbrev Operator := G →L[ℂ] G

/-- Matrix of the self-adjoint real part of the quantized energy. -/
def symCell (H : Freq → Freq → Operator (G:=G)) (m k : Freq) : Operator (G:=G) :=
  ((2:ℂ)⁻¹) • (H (m-k) k + ContinuousLinearMap.adjoint (H (k-m) m))

theorem sym_decay (H : Freq → Freq → Operator (G:=G)) {C : ℝ}
    (h : ∀ a k, ‖H a k‖ ≤ C*FourierSchur.latticeWeight 4 a) (m k : Freq) :
    ‖symCell H m k‖ ≤ C*FourierSchur.latticeWeight 4 (m-k) := by
  have rev : FourierSchur.latticeWeight 4 (k-m) = FourierSchur.latticeWeight 4 (m-k) := by
    have even (d : Freq) : FourierSchur.latticeWeight 4 (-d) = FourierSchur.latticeWeight 4 d := by
      simp only [FourierSchur.latticeWeight,Prod.fst_neg,Prod.snd_neg,Int.natAbs_neg]
    exact (congrArg (FourierSchur.latticeWeight 4) (neg_sub m k).symm).trans (even _)
  have b := h (k-m) m
  rw [rev] at b
  have s := (norm_add_le (H (m-k) k) (ContinuousLinearMap.adjoint (H (k-m) m))).trans
    (add_le_add (h (m-k) k) ((ContinuousLinearMap.adjoint.norm_map _).le.trans b))
  rw [symCell,norm_smul ((2:ℂ)⁻¹) (H (m-k) k + ContinuousLinearMap.adjoint (H (k-m) m)),norm_inv]
  norm_num
  linarith

#print axioms sym_decay
end Energy
end
end Schlafli.CutoffCommutator
