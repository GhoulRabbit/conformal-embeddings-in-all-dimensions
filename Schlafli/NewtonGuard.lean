import Schlafli.FiniteToSmooth

namespace Schlafli.NewtonGuard
open FiniteToSmooth NewtonGain
noncomputable section

def cutoff (T : ℝ) : ℕ → ℝ
  | 0 => T
  | n+1 => cutoff T n ^ (3/2:ℝ)

theorem cutoff_ge_one {T : ℝ} (h : 1 ≤ T) (n : ℕ) : 1 ≤ cutoff T n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Real.one_le_rpow ih (by norm_num)

def firstCutoff (C D H ρ : ℝ) := max 4 (max (C+D) (2*H/ρ))

theorem firstCutoff_ok (C D H ρ : ℝ) (hr : 0 < ρ) :
    let T := firstCutoff C D H ρ
    4 ≤ T ∧ C+D ≤ T^4 ∧ H/T^11 ≤ ρ/2 := by
  let T := firstCutoff C D H ρ
  change 4 ≤ T ∧ _ ∧ _
  have four : 4 ≤ T := le_max_left _ _
  have one : 1 ≤ T := by linarith
  have t4 : T ≤ T^4 := by simpa using (pow_le_pow_right₀ one (by decide : 1 ≤ 4))
  have t11 : T ≤ T^11 := by simpa using (pow_le_pow_right₀ one (by decide : 1 ≤ 11))
  have e : C+D ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have a : 2*H/ρ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have pr : 0 < T^11 := pow_pos (by linarith) _
  refine ⟨four,e.trans t4,(div_le_iff₀ pr).mpr ?_⟩
  have b := (div_le_iff₀ hr).mp (a.trans t11)
  linarith

variable {W X Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- X measures the low correction norm on the ambient torus, W the norm three
derivatives higher, and Y the low residual norm on the ball. P may include
restriction of torus corrections and addition of the fixed reference.
The inputs are estimates on actual vectors and operators. In particular the
guard, residual sequence, scale schedule and every scalar tail estimate are
constructed rather than passed to the iteration lemma. -/
def of_updates (inc : W →L[ℝ] X) (P : X → Y) (h : Y)
    (z d : ℕ → W) (v : ℕ → X) (L : ℕ → X →L[ℝ] Y)
    (A B ρ : ℝ) (K D : ℕ → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ m, 0 ≤ K m) (hD : ∀ m, 0 ≤ D m) (hρ : 0 < ρ)
    (init : z 0 = 0) (next : ∀ n, z (n+1) = z n + d n)
    (T : ℝ) (hT : firstCutoff (2*B*A^2) (K 28+2*B*(D 28)^2) (A+D 28) ρ ≤ T)
    (small : ‖h - P 0‖ ≤ 1/T^16)
    (solve : ∀ n, ‖z n‖ < ρ → L n (v n) = h-P (inc (z n)))
    (quad : ∀ n, ‖z n‖ < ρ →
      ‖P (inc (z n)+inc (d n))-P (inc (z n))-L n (inc (d n))‖ ≤ B*‖inc (d n)‖^2)
    (tail : ∀ m n, ‖z n‖ < ρ → ‖L n (v n-inc (d n))‖ ≤ K m/(cutoff T n)^m)
    (size : ∀ m n, ‖z n‖ < ρ → ‖inc (d n)‖ ≤
      A*(cutoff T n)^2*‖h-P (inc (z n))‖+D m/(cutoff T n)^m)
    (band : ∀ n, ‖z n‖ < ρ → ‖d n‖ ≤ (cutoff T n)^3 * ‖inc (d n)‖) :
    FiniteEstimates (cutoff T) (fun n => ‖h-P (inc (z n))‖) := by
  let C := 2*B*A^2
  let Z := fun m : ℕ => K m+2*B*(D m)^2
  let H := A+D 28
  have start := firstCutoff_ok C (Z 28) H ρ hρ
  have four : 4 ≤ T := start.1.trans hT
  have one : 1 ≤ T := by linarith
  have cc : 0 ≤ C := by dsimp [C]; positivity
  have zz (m : ℕ) : 0 ≤ Z m := add_nonneg (hK m) (mul_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg _))
  have nn : 0 ≤ H := add_nonneg hA (hD _)
  have c0 : 0 ≤ firstCutoff C (Z 28) H ρ := by linarith [start.1]
  have cpos : 0 < firstCutoff C (Z 28) H ρ := by linarith [start.1]
  have cs := start.2.1.trans (pow_le_pow_left₀ c0 hT 4)
  have ds := (div_le_div_of_nonneg_left nn (pow_pos cpos 11) (pow_le_pow_left₀ c0 hT 11)).trans start.2.2
  have rec (m n : ℕ) (hw : ‖z n‖ < ρ) :
      ‖h-P (inc (z (n+1)))‖ ≤ C*(cutoff T n)^4*‖h-P (inc (z n))‖^2+Z m/(cutoff T n)^m := by
    rw [next,map_add]
    exact NewtonGain.smoothed_step P (L n) _ _ _ h (solve n hw) _ A B (K m) (D m) m
      (cutoff_ge_one one n) hB (quad n hw) (tail m n hw) (size m n hw)
  refine { guard := fun n => ‖z n‖, ρ := ρ, C := C, D := Z 28, H := H,
           scale0 := four, scaleStep := fun _ => rfl, nonneg := fun n => norm_nonneg _,
           C_nonneg := cc, H_nonneg := nn, radius := hρ, initial := ?_, guard0 := ?_,
           startupSize := cs, displacement := ds, step := ?_,
           tails := fun m => ⟨Z m,zz m,rec m⟩ }
  · change ‖h-P (inc (z 0))‖*T^16 ≤ 1
    rw [init,map_zero]
    exact (le_div_iff₀ (pow_pos (by linarith) _)).mp small
  · simp [init]
  · intro n hn he
    refine ⟨rec 28 n hn,?_⟩
    let θ := cutoff T n
    have pos : 0 < θ := lt_of_lt_of_le zero_lt_one (cutoff_ge_one one n)
    have err : ‖h-P (inc (z n))‖ ≤ 1/θ^16 := (le_div_iff₀ (pow_pos pos 16)).mpr he
    have bm : 0 ≤ A*θ^2 := by positivity
    have ord : 1/θ^28 ≤ 1/θ^14 :=
      one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ (cutoff_ge_one one n) (by decide : 14 ≤ 28))
    have lo : ‖inc (d n)‖ ≤ (A+D 28)/θ^14 := by
      calc
        _ ≤ A*θ^2*‖h-P (inc (z n))‖ + D 28/θ^28 := size 28 n hn
        _ ≤ A*θ^2*(1/θ^16) + D 28*(1/θ^14) := by
          rw [div_eq_mul_one_div (D 28)]
          exact add_le_add (mul_le_mul_of_nonneg_left err bm) (mul_le_mul_of_nonneg_left ord (hD _))
        _ = _ := by field_simp [pos.ne']; ring
    have dw := (band n hn).trans (mul_le_mul_of_nonneg_left lo (pow_nonneg pos.le 3))
    have bal : θ^3*((A+D 28)/θ^14) = H/θ^11 := by dsimp [H]; field_simp [pos.ne']; ring
    change ‖z (n+1)‖ ≤ ‖z n‖+H/θ^11
    rw [next]
    exact (norm_add_le _ _).trans (add_le_add_left (dw.trans_eq bal) _)

#print axioms of_updates
end
end Schlafli.NewtonGuard

