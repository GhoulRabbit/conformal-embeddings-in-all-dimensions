import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Schlafli.FourierShifts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]

noncomputable def unit (k : E) : E := ‖k‖⁻¹ • k

private theorem norm_unit {k : E} (hk : k ≠ 0) : ‖unit k‖ = 1 := by
  simp [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg k)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]

private theorem restore {k : E} (hk : k ≠ 0) : ‖k‖ • unit k = k := by
  simp [unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk)]

theorem direction_shift {k m : E} (hk : k ≠ 0) (hm : m ≠ 0) :
    ‖k‖ * ‖unit k-unit m‖ ≤ 2*‖k-m‖ := by
  have hrest : ‖m-‖k‖ • unit m‖ = |‖m‖-‖k‖| := by
    calc
      _ = ‖(‖m‖-‖k‖) • unit m‖ := by rw [sub_smul,restore hm]
      _ = _ := by rw [norm_smul,norm_unit hm,Real.norm_eq_abs,mul_one]
  calc
    _ = ‖‖k‖ • (unit k-unit m)‖ := by simp [norm_smul]
    _ = ‖(k-m)+(m-‖k‖ • unit m)‖ := by rw [smul_sub,restore hk,sub_add_sub_cancel]
    _ ≤ ‖k-m‖+‖m-‖k‖ • unit m‖ := norm_add_le _ _
    _ ≤ 2*‖k-m‖ := by
      rw [hrest,abs_sub_comm]
      linarith [abs_norm_sub_norm_le k m]

/-- The value at zero can be assigned separately. Both small shifts and
shifts across zero have the same frequency-independent bound. -/
theorem symbol_shift (H : E → V) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hom : ∀ k ≠ 0, H k = H (unit k))
    (lip : ∀ a b, ‖a‖ = 1 → ‖b‖ = 1 → ‖H a-H b‖ ≤ L*‖a-b‖)
    (at_zero : ∀ k, ‖H k-H 0‖ ≤ B) (k m : E) :
    ‖k‖*‖H k-H m‖ ≤ max (2*L) B * ‖k-m‖ := by
  by_cases hk : k=0
  · subst k
    simpa using mul_nonneg (hB.trans (le_max_right (2*L) B)) (norm_nonneg (-m))
  by_cases hm : m=0
  · subst m
    rw [sub_zero,mul_comm ‖k‖]
    exact mul_le_mul_of_nonneg_right ((at_zero k).trans (le_max_right _ _)) (norm_nonneg k)
  calc
    _ ≤ ‖k‖*(L*‖unit k-unit m‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ = ‖H (unit k)-H (unit m)‖ := by rw [← hom k hk,← hom m hm]
        _ ≤ _ := lip _ _ (norm_unit hk) (norm_unit hm)
    _ = L*(‖k‖*‖unit k-unit m‖) := by ring
    _ ≤ L*(2*‖k-m‖) := mul_le_mul_of_nonneg_left (direction_shift hk hm) hL
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm L 2]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Uniform bound for the frequency multiplier φ(k/N). This is the
gain of one derivative in the spectral-cutoff commutator. -/
theorem cutoff_shift (φ : E → ℝ) {L N : ℝ} (hL : 0 ≤ L) (hN : 1 ≤ N)
    (lip : ∀ x y, |φ x-φ y| ≤ L*‖x-y‖) (range : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1)
    (support : ∀ x, 2 ≤ ‖x‖ → φ x=0) (k m : E) :
    (1+‖k‖)*|φ (N⁻¹ • k)-φ (N⁻¹ • m)| ≤ (3*L+1)*‖k-m‖ := by
  have hn : 0 < N := by linarith
  let d := |φ (N⁻¹ • k)-φ (N⁻¹ • m)|
  have hd : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [(range (N⁻¹ • k)).1,(range (N⁻¹ • m)).2],
      by linarith [(range (N⁻¹ • k)).2,(range (N⁻¹ • m)).1]⟩
  have nlip : N*d ≤ L*‖k-m‖ := by
    have h := lip (N⁻¹ • k) (N⁻¹ • m)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)] at h
    change d ≤ _ at h
    calc
      _ ≤ N*(L*(N⁻¹*‖k-m‖)) := mul_le_mul_of_nonneg_left h hn.le
      _ = _ := by rw [← mul_assoc,mul_comm N L,mul_assoc L N,← mul_assoc N,
                        mul_inv_cancel₀ hn.ne',one_mul]
  change (1+‖k‖)*d ≤ _
  by_cases dz : d=0
  · rw [dz,mul_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  have vanish (x : E) (h : 2*N ≤ ‖x‖) : φ (N⁻¹ • x)=0 := by
    apply support
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),← div_eq_inv_mul]
    exact (le_div_iff₀ hn).mpr h
  have bound : ‖k‖ ≤ 2*N+‖k-m‖ := by
    by_contra! h
    have hk : 2*N ≤ ‖k‖ := by linarith [norm_nonneg (k-m)]
    have hm : 2*N ≤ ‖m‖ := by linarith [norm_sub_norm_le k m]
    exact dz (by simp [d,vanish k hk,vanish m hm])
  calc
    _ ≤ (3*N+‖k-m‖)*d := mul_le_mul_of_nonneg_right (by linarith) hd
    _ = 3*(N*d)+‖k-m‖*d := by ring
    _ ≤ 3*(L*‖k-m‖)+‖k-m‖*1 := add_le_add (by linarith) (mul_le_mul_of_nonneg_left hd1 (norm_nonneg _))
    _ = _ := by ring

#print axioms direction_shift
#print axioms symbol_shift
#print axioms cutoff_shift
end Schlafli.FourierShifts
