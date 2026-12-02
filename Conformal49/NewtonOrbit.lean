import Conformal49.NewtonRecurrence
import Schlafli.PolynomialLossNewton

/-! The actual sequence of backgrounds and its two consecutive frequencies.
The cutoff supports stay inside the preceding physical window, while every
window contains the fixed positive-radius ball B(0,c). -/
namespace Conformal49.NewtonOrbit
open Set Filter Metric PhysicalJetBounds NewtonFrame NewtonState NewtonPacket
open Schlafli NewtonGuard Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1100000

def previous (S : ℝ) (n : ℕ) := NewtonGuard.cutoff S n
def frequency (S : ℝ) (n : ℕ) := previous S (n+1)

theorem frequencies {S : ℝ} (four : 4 ≤ S) (n : ℕ) :
    (2:ℝ)^n*S ≤ previous S n ∧ 1 ≤ previous S n ∧ previous S n ≤ frequency S n ∧
      (previous S n)^3 = (frequency S n)^2 := by
  have one : 1 ≤ S := by linarith
  have base (i : ℕ) : 1 ≤ previous S i := cutoff_ge_one one i
  have pos (i : ℕ) : 0 < previous S i := zero_lt_one.trans_le (base i)
  have next (i : ℕ) : previous S (i+1) = previous S i * Real.sqrt (previous S i) := by
    change previous S i ^ (3/2:ℝ) = _
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (pos i),Real.rpow_one,←Real.sqrt_eq_rpow]
  have ex (i : ℕ) (hi : S ≤ previous S i) : 2*previous S i ≤ previous S (i+1) := by
    have ss : 2 ≤ Real.sqrt (previous S i) := by
      nlinarith only [Real.sq_sqrt (pos i).le,Real.sqrt_nonneg (previous S i),four,hi]
    rw [next,mul_comm]
    exact mul_le_mul_of_nonneg_left ss (pos i).le
  have grow (i : ℕ) : (2:ℝ)^i*S ≤ previous S i := by
    induction i with
    | zero => simp [previous,NewtonGuard.cutoff]
    | succ i ih =>
      have ahead : S ≤ (2:ℝ)^i*S := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      calc
        _ = 2*((2:ℝ)^i*S) := by rw [pow_succ]; ring
        _ ≤ 2*previous S i := by linarith
        _ ≤ _ := ex i (ahead.trans ih)
  have sb := (le_mul_of_one_le_left (zero_le_one.trans one) (show 1 ≤ (2:ℝ)^n from one_le_pow₀ (by norm_num))).trans (grow n)
  refine ⟨grow n,base n,?_,?_⟩
  · change _ ≤ previous S (n+1)
    linarith [ex n sb,pos n]
  · unfold frequency; rw [next,mul_pow,Real.sq_sqrt (pos n).le]; ring

theorem cut_one {S : ℝ} (h : 4 ≤ S) (n : ℕ) : 1 ≤ frequency S n := (frequencies h (n+1)).2.1
theorem covers_width (s : Frame) {S : ℝ} (h : 4 ≤ S) (large : 4/s.c ≤ S) (n : ℕ) :
    (NewtonLocalForcing.width s.c n)⁻¹ ≤ previous S n := by
  rw [(NewtonLocalForcing.radii s.cpos n).2.2.2.2,mul_comm]
  exact (mul_le_mul_of_nonneg_left large (by positivity)).trans (frequencies h n).1

def orbit (s : Frame) (g : Target s) (S : ℝ) (four : 4 ≤ S) : ℕ → Packet
  | 0 => empty
  | n+1 =>
    let p := orbit s g S four n
    plus p (increment s g p n (frequency S n) (cut_one four n))

def step (s : Frame) (g : Target s) (S : ℝ) (four : 4 ≤ S) (n : ℕ) :=
  increment s g (orbit s g S four n) n (frequency S n) (cut_one four n)

theorem band (s : Frame) (g : Target s) {S : ℝ} (four : 4 ≤ S) (n : ℕ) :
    limited (orbit s g S four n) (previous S n) := by
  induction n with
  | zero => exact empty_limited S
  | succ n ih =>
    exact plus_limited ih (NewtonRawFilter.limited_low s.chart (raw s g (orbit s g S four n) n) (cut_one four n))
      (frequencies four n).2.2.1

theorem field_step (s : Frame) (g : Target s) {S : ℝ} (four : 4 ≤ S) (n : ℕ) :
    field (orbit s g S four (n+1)) = field (orbit s g S four n)+field (step s g S four n) := field_plus ..
theorem factor_step (s : Frame) (g : Target s) {S : ℝ} (four : 4 ≤ S) (n : ℕ) :
    factor (orbit s g S four (n+1)) = factor (orbit s g S four n)+factor (step s g S four n) := factor_plus ..

structure Success (s : Frame) (g : Target s) (S : ℝ) (four : 4 ≤ S) : Prop where
  good : ∀ n, size (orbit s g S four n) (level s) < tolerance s
  vanish : Tendsto (fun n => error s g (orbit s g S four n) n) atTop (𝓝 0)
  field_sum : NashSmoothLimit.Controlled (fun n => field (step s g S four n))
  factor_sum : NashSmoothLimit.Controlled (fun n => factor (step s g S four n))

theorem converges (s : Frame) (A : ℕ → ℝ) (an : ∀ j, 0 ≤ A j) :
    ∃ (S : ℝ) (four : 4 ≤ S) (ε : ℝ), 0 < ε ∧ ∀ g : Target s, dataBounds s g A →
    error s g empty 0 ≤ ε → Success s g S four := by
  obtain ⟨C,K,cn,kn,rec⟩ := NewtonRecurrence.recurrence s A an
  obtain ⟨B,bn,move⟩ := NewtonStepBounds.size_bound s
  let d := level s+17
  let J := 45+d
  let ρ := tolerance s
  have rp : 0 < ρ := tolerance_pos s
  let V := firstCutoff C (K (28+6*J)) B ρ
  have initT := firstCutoff_ok C (K (28+6*J)) B ρ rp
  let S := max V (4/s.c)
  have four : 4 ≤ S := initT.1.trans (le_max_left ..)
  let θ := frequency S
  have u (n : ℕ) : 1 ≤ θ n := cut_one four n
  have st : ∀ n, θ (n+1)=θ n^(3/2:ℝ) := fun _ => rfl
  have vT : V ≤ θ 0 := (le_max_left V (4/s.c)).trans ((frequencies four 0).2.2.1)
  have vp : 0 < V := by linarith [initT.1]
  have t4 : 4 ≤ θ 0 := initT.1.trans vT
  have csize := initT.2.1.trans (pow_le_pow_left₀ vp.le vT 4)
  have budget : (B+0)/(θ 0)^11 ≤ ρ/2 := by
    rw [add_zero]
    exact (div_le_div_of_nonneg_left bn (pow_pos vp 11) (pow_le_pow_left₀ vp.le vT 11)).trans initT.2.2
  let ε := 1/(θ 0)^(4*J+16)
  have tp : 0 < θ 0 := zero_lt_one.trans_le (u 0)
  refine ⟨S,four,ε,by dsimp only [ε]; positivity,?_⟩
  intro g gb small
  let p := orbit s g S four
  let e := fun n => error s g (p n) n
  let w := fun n => size (p n) (level s)
  have en (n : ℕ) : 0 ≤ e n := error_nn ..
  have pp (n : ℕ) := (frequencies four n).2
  have width (n : ℕ) := covers_width s four (le_max_right ..) n
  have bounds (m n : ℕ) (valid : w n < ρ) :
      e (n+1) ≤ C*(θ n)^(2*45)*(e n)^2+K m/(θ n)^m :=
    rec g gb (p n) n _ _ (pp n).1 (u n) (pp n).2.1 (pp n).2.2.le (width n) (band s g four n) valid m
  have motion (n : ℕ) (valid : w n < ρ) : w (n+1) ≤ w n+B*(θ n)^d*e n+0/(θ n)^16 := by
    rw [zero_div,add_zero]
    exact (plus_size (p n) (step s g S four n) _).trans (add_le_add_left
      (move g A an gb (p n) n _ _ (pp n).1 (u n) (pp n).2.1 (width n) (band s g four n) valid (level s)) _)
  have small0 : θ 0^(4*J+16)*e 0 ≤ 1 := by
    have a := (le_div_iff₀ (pow_pos tp (4*J+16))).mp small
    exact (mul_comm ..).le.trans a
  let R := PolynomialLossNewton.estimates θ e w 45 d J C B 0 ρ K (by dsimp [J]; omega)
    (by dsimp [J]; omega) t4 u st en cn bn le_rfl kn rp (empty_size _).le small0 csize budget bounds motion
  obtain ⟨ok,rapid,_⟩ := FiniteToSmooth.guard_and_decay R
  have good (n) : w n < ρ := ok n
  have fast (m : ℕ) : ∃ H : ℝ, 0 ≤ H ∧ ∀ n, θ n^m*e n ≤ H := by
    obtain ⟨H,hn,cap⟩ := rapid m
    refine ⟨H,hn,fun n => ?_⟩
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (en n) (one_le_pow₀ (u n) (n := 4*J)))
      (pow_nonneg (zero_le_one.trans (u n)) m)).trans (cap n)
  have two : 2 ≤ θ 0 := by linarith
  have zero := (NashSmoothLimit.summable_bernstein θ e two st en fast 0).tendsto_atTop_zero
  choose H hn low using NewtonStepBounds.low_jets s
  have jets (j n : ℕ) := low j g A an gb (p n) n _ _ (pp n).1 (u n) (pp n).2.1 (width n)
    (band s g four n) (good n)
  refine ⟨good,by simpa using zero,?_,?_⟩
  · apply NashSmoothLimit.controlled_of_scale θ e two st en fast _ (fun n => field_smooth _) (fun j => j+17) H
    intro j n x
    simpa only [mul_assoc] using (jets j n).1 j le_rfl x (mem_univ _)
  · apply NashSmoothLimit.controlled_of_scale θ e two st en fast _ (fun n => factor_smooth _) (fun j => j+17) H
    intro j n x
    simpa only [mul_assoc] using (jets j n).2 j le_rfl x (mem_univ _)

end
end Conformal49.NewtonOrbit
