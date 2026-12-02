import Conformal49.GuardedFourier

/-! Weighted absolute Fourier sums in four variables. Sharp truncation gives
a fixed finite loss for the retained low norm and an arbitrary inverse power
for the discarded tail. -/
namespace Conformal49.NewtonSpectrum
open Set Filter TorusFourier FrequencyGrid FiniteDepthSummation
open scoped Topology ContDiff
noncomputable section

def keep (T : ℝ) (c : Mode → ℂ) (k : Mode) := if radius k ≤ T then c k else 0
def drop (T : ℝ) (c : Mode → ℂ) (k : Mode) := if T < radius k then c k else 0
def mass (s : ℕ) (c : Mode → ℂ) (k : Mode) := ‖c k‖*radius k^s
def grade (s : ℕ) (c : Mode → ℂ) := ∑' k, mass s c k

theorem nonneg (s : ℕ) (c : Mode → ℂ) : 0 ≤ grade s c :=
  tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (radius_pos k).le _)

theorem split (T : ℝ) (c : Mode → ℂ) (k : Mode) : keep T c k + drop T c k = c k := by
  by_cases h : radius k ≤ T <;> simp [keep,drop,h,not_lt_of_ge,lt_of_not_ge]

private theorem majorant {s : ℕ} {c : Mode → ℂ} {B : ℝ}
    (bound : ∀ k, mass s c k ≤ B*(1/radius k^8)) :
    Summable (mass s c) ∧ grade s c ≤ B*latticeMass := by
  have ss := inverse_summable.mul_left B
  have sm := ss.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg (c k)) (pow_nonneg (radius_pos k).le _)) bound
  exact ⟨sm,(sm.tsum_le_tsum bound ss).trans_eq (tsum_mul_left)⟩

theorem retained {T B : ℝ} (t1 : 1 ≤ T) {c : Mode → ℂ} (bn : 0 ≤ B) (low : ∀ k, ‖c k‖ ≤ B) (s : ℕ) :
    Summable (mass s (keep T c)) ∧ grade s (keep T c) ≤ (B*T^(s+8))*latticeMass := by
  apply majorant
  intro k
  have rp := radius_pos k
  by_cases on : radius k ≤ T
  · simp only [mass,keep,if_pos on,mul_one_div,le_div_iff₀ (pow_pos rp 8),mul_assoc,←pow_add]
    exact mul_le_mul (low k) (pow_le_pow_left₀ rp.le on _) (pow_nonneg rp.le _) bn
  · simp only [mass,keep,if_neg on,norm_zero,zero_mul]
    positivity

theorem discarded {T H : ℝ} (t1 : 1 ≤ T) {c : Mode → ℂ} (hn : 0 ≤ H) (s m : ℕ)
    (high : ∀ k, ‖c k‖*radius k^(s+m+8) ≤ H) :
    Summable (mass s (drop T c)) ∧ grade s (drop T c) ≤ (H/T^m)*latticeMass := by
  apply majorant
  intro k
  have tp := zero_lt_one.trans_le t1
  have rp := radius_pos k
  by_cases on : T < radius k
  · simp only [mass,drop,if_pos on,mul_one_div,le_div_iff₀ (pow_pos rp 8),le_div_iff₀ (pow_pos tp m)]
    calc
      _ ≤ ‖c k‖*radius k^s*radius k^8*radius k^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le on.le _) (by positivity)
      _ = ‖c k‖*radius k^(s+m+8) := by simp only [pow_add]; ring
      _ ≤ H := high k
  · simp only [mass,drop,if_neg on,norm_zero,zero_mul]
    positivity

theorem guard {T : ℝ} (t1 : 1 ≤ T) (c : Mode → ℂ) (s d : ℕ) (sm : Summable (mass d (keep T c))) :
    Summable (mass s (keep T c)) ∧ grade s (keep T c) ≤ T^(s-d)*grade d (keep T c) := by
  have pn := zero_le_one.trans t1
  have cap (k : Mode) : mass s (keep T c) k ≤ T^(s-d)*mass d (keep T c) k := by
    by_cases on : radius k ≤ T
    · simp only [mass,keep,if_pos on]
      have bd : radius k^s ≤ radius k^d*T^(s-d) := by
        rcases le_total s d with le | le
        · rw [Nat.sub_eq_zero_of_le le,pow_zero,mul_one]
          exact pow_le_pow_right₀ (radius_ge k) le
        · conv_lhs => rw [← Nat.add_sub_of_le le]
          rw [pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos k).le on _) (pow_nonneg (radius_pos k).le _)
      exact (mul_le_mul_of_nonneg_left bd (norm_nonneg _)).trans_eq (by ring)
    · simp [mass,keep,on]
  have ss := sm.mul_left (T^(s-d))
  have reg := ss.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg (keep T c k)) (pow_nonneg (radius_pos k).le _)) cap
  exact ⟨reg,(reg.tsum_le_tsum cap ss).trans_eq (tsum_mul_left)⟩

theorem from_function (f : TorusFourier.Field) (sf : ContDiff ℝ ∞ (f ∘ descend))
    {H : ℝ} (hn : 0 ≤ H) {j : ℕ} (bound : PhysicalJetBounds.JetsOn univ (f ∘ descend) j H) :
    ∀ k, ‖coeff f k‖*radius k^j ≤ H := fun k =>
  (FiniteDepthFourier.coefficients f (sf.of_le (WithTop.coe_le_coe.mpr le_top)) hn
    (fun x => bound j le_rfl x (mem_univ _)) k).trans
    (max_le (JetAlgebra.sup_of_periodic f.continuous hn bound) le_rfl)

end
end Conformal49.NewtonSpectrum
