import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Schlafli.NewtonGain

/-- Sobolev residual of one smoothed update. Each tail constant is fixed
over all steps. The radius is shared only through the finitely many startup norms. -/
def ResidualBound (θ e : ℕ → ℝ) (C D : ℝ) (m : ℕ) : Prop :=
  ∀ n, e (n+1) ≤ C*(θ n)^4*(e n)^2 + D/(θ n)^m

/-- Use the exact unsmoothed linear solve only at the current iterate.
The operator norm here is between the two chosen low-order Sobolev spaces. -/
theorem smoothed_step {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X → Y) (L : X →L[ℝ] Y) (x v d : X) (h : Y)
    (solve : L v=h-P x) (T A B K D : ℝ) (m : ℕ)
    (ht : 1 ≤ T) (b0 : 0 ≤ B)
    (remainder : ‖P (x+d)-P x-L d‖ ≤ B*‖d‖^2)
    (tail : ‖L (v-d)‖ ≤ K/T^m)
    (size : ‖d‖ ≤ A*T^2*‖h-P x‖+D/T^m) :
    ‖h-P (x+d)‖ ≤ (2*B*A^2)*T^4*‖h-P x‖^2+(K+2*B*D^2)/T^m := by
  have ht0 : 0 < T := by linarith
  have hm : 1 ≤ T^m := one_le_pow₀ ht
  have hdom : (D/T^m)^2 ≤ D^2/T^m := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (pow_nonneg ht0.le m)])
  have hh : ‖h-P (x+d)‖ ≤ ‖L (v-d)‖+‖P (x+d)-P x-L d‖ := by
    have eq : h-P (x+d) = L (v-d)-(P (x+d)-P x-L d) := by rw [map_sub,solve]; abel
    rw [eq]
    exact norm_sub_le _ _
  have sq := pow_le_pow_left₀ (norm_nonneg d) size 2
  have sep : (A*T^2*‖h-P x‖+D/T^m)^2 ≤ 2*(A*T^2*‖h-P x‖)^2+2*(D/T^m)^2 := by
    nlinarith [sq_nonneg (A*T^2*‖h-P x‖-D/T^m)]
  calc
    _ ≤ K/T^m+B*‖d‖^2 := hh.trans (add_le_add tail remainder)
    _ ≤ K/T^m+B*(2*(A*T^2*‖h-P x‖)^2+2*(D^2/T^m)) := by
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left ((sq.trans sep).trans (by linarith)) b0
    _ = _ := by ring

/-- Simultaneous continuation: the estimates may be available only inside
the admissible ball. The increment budget keeps every subsequent iterate inside. -/
theorem stays_and_starts {θ e w : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (he0 : e 0*θ 0^16 ≤ 1) (hw0 : w 0 ≤ 0)
    (update : ∀ n, w n < ρ → e n*θ n^16 ≤ 1 →
      e (n+1)*θ (n+1)^16 ≤ 1 ∧ w (n+1) ≤ w n+ρ/2*(1/2:ℝ)^n) :
    ∀ n, e n*θ n^16 ≤ 1 ∧ w n < ρ := by
  have track : ∀ n, e n*θ n^16 ≤ 1 ∧ w n ≤ ρ*(1-(1/2:ℝ)^n) := by
    intro n
    induction n with
    | zero => exact ⟨he0,by simpa using hw0⟩
    | succ n ih =>
      have smaller : w n < ρ := by nlinarith [ih.2, mul_pos hρ (pow_pos (by norm_num : (0:ℝ)<1/2) n)]
      have h := update n smaller ih.1
      refine ⟨h.1,?_⟩
      rw [pow_succ]
      linarith [h.2,ih.2]
  intro n
  exact ⟨(track n).1,by nlinarith [(track n).2, mul_pos hρ (pow_pos (by norm_num : (0:ℝ)<1/2) n)]⟩

theorem next_weight {x y : ℝ} (hx : 1 ≤ x) (hs : y^2 = x^3)
    (b m : ℕ) (h : 3*b ≤ 2*m) : y^b ≤ x^m := by
  have xp : 0 < x := by linarith
  apply le_of_sq_le_sq _ (pow_nonneg xp.le _)
  calc
    (y^b)^2 = (y^2)^b := by rw [←pow_mul,←pow_mul,Nat.mul_comm b 2]
    _ = x^(3*b) := by rw [hs,pow_mul]
    _ ≤ x^(2*m) := pow_le_pow_right₀ hx h
    _ = (x^m)^2 := by rw [←pow_mul,Nat.mul_comm m 2]

private theorem absorb {x e r C D K : ℝ} {m a : ℕ}
    (hx : 1 ≤ x) (he : 0 ≤ e) (hc : 0 ≤ C)
    (h : r ≤ C*x^4*e^2+D/x^m) (hK : e*x^a ≤ K)
    (hm : m+4 ≤ 2*a) : r*x^m ≤ C*K^2+D := by
  have xp : 0 < x := by linarith
  have hm' := pow_le_pow_right₀ hx hm
  have ea := mul_nonneg he (pow_nonneg xp.le a)
  calc
    _ ≤ (C*x^4*e^2+D/x^m)*x^m := mul_le_mul_of_nonneg_right h (pow_nonneg xp.le _)
    _ = C*(e^2*x^(m+4))+D := by rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ xp.ne'),pow_add]; ring
    _ ≤ C*(e^2*x^(2*a))+D := by gcongr
    _ = C*(e*x^a)^2+D := by rw [mul_pow,←pow_mul,Nat.mul_comm a 2]
    _ ≤ _ := by gcongr

theorem start_one_step {x y e r C D : ℝ} (hx : 1 ≤ x) (hs : y^2=x^3)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hc : 0 ≤ C) (hprev : e*x^16 ≤ 1)
    (hstep : r ≤ C*x^4*e^2+D/x^28) (hsize : C+D ≤ x^4) : r*y^16 ≤ 1 := by
  have xp : 0 < x := by linarith
  have h := absorb hx he hc hstep hprev (by decide : 28+4 ≤ 2*16)
  have hy := next_weight hx hs 16 24 (by decide)
  apply (le_of_mul_le_mul_right _ (pow_pos xp 4))
  calc
    _ ≤ (r*x^24)*x^4 := by gcongr
    _ = r*x^28 := by ring
    _ ≤ C+D := by simpa using h
    _ ≤ 1*x^4 := by simpa using hsize

/-- The PDE estimates need only hold at admissible backgrounds. The
two inductive bounds close together; no a priori bound on all iterates. -/
theorem guarded_startup {θ e w : ℕ → ℝ} {C D H ρ : ℝ}
    (ht : ∀ n, 1 ≤ θ n) (hs : ∀ n, θ (n+1)^2=θ n^3)
    (hd : ∀ n, 2*θ n ≤ θ (n+1)) (he : ∀ n, 0 ≤ e n)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hp : 0 < ρ) (init : e 0*θ 0^16 ≤ 1)
    (hw : w 0 ≤ 0) (hconst : ∀ n, C+D ≤ θ n^4) (hbudget : H/θ 0^11 ≤ ρ/2)
    (step : ∀ n, w n < ρ → e n*θ n^16 ≤ 1 →
      e (n+1) ≤ C*θ n^4*(e n)^2+D/θ n^28 ∧ w (n+1) ≤ w n+H/θ n^11) :
    ∀ n, e n*θ n^16 ≤ 1 ∧ w n < ρ := by
  have budget : ∀ n, H/θ n^11 ≤ ρ/2*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simpa using hbudget
    | succ n ih =>
      have x : 0 < θ n := by linarith [ht n]
      have y : 0 < θ (n+1) := by linarith [ht (n+1)]
      have twice : 2*(θ n)^11 ≤ (θ (n+1))^11 := by
        calc
          _ ≤ (2*θ n)^11 := by rw [mul_pow]; gcongr; norm_num
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (hd n) 11
      calc
        _ ≤ H/(2*θ n^11) := div_le_div_of_nonneg_left hh (by positivity) twice
        _ = (H/θ n^11)*(1/2) := by ring
        _ ≤ (ρ/2*(1/2:ℝ)^n)*(1/2) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  apply stays_and_starts hp init hw
  intro n win ein
  obtain ⟨r,d⟩ := step n win ein
  exact ⟨start_one_step (ht n) (hs n) (he n) (he (n+1)) hc ein r (hconst n),
    d.trans (add_le_add_left (budget n) _)⟩

/-- A single finite tail order (28) suffices to start the iteration. -/
theorem startup {θ e : ℕ → ℝ} {C D : ℝ}
    (ht : ∀ n, 1 ≤ θ n) (hs : ∀ n, θ (n+1)^2 = θ n^3)
    (he : ∀ n, 0 ≤ e n) (hc : 0 ≤ C)
    (hstep : ResidualBound θ e C D 28) (hsize : ∀ n, C+D ≤ θ n^4)
    (hinit : e 0*θ 0^16 ≤ 1) : ∀ n, e n*θ n^16 ≤ 1 := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    exact start_one_step (ht n) (hs n) (he n) (he (n+1)) hc ih (hstep n) (hsize n)

/-- Once started, the same actual residual decays faster than every
power of the cutoff. No uniform bound on the hierarchy of tail constants. -/
theorem all_orders {θ e : ℕ → ℝ} {C : ℝ}
    (ht : ∀ n, 1 ≤ θ n) (hs : ∀ n, θ (n+1)^2 = θ n^3)
    (he : ∀ n, 0 ≤ e n) (hc : 0 ≤ C)
    (tails : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ResidualBound θ e C D m)
    (base : ∀ n, e n*θ n^16 ≤ 1) :
    ∀ a : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, e n*θ n^a ≤ K := by
  have gain : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, e n*θ n^(16+j) ≤ K := by
    intro j
    induction j with
    | zero => exact ⟨1,zero_le_one,base⟩
    | succ j ih =>
      obtain ⟨K,hK,hB⟩ := ih
      let m := 28+2*j
      obtain ⟨D,hD,hr⟩ := tails m
      let b := 16+(j+1)
      let c := C*K^2+D
      refine ⟨max (e 0*θ 0^b) c, ?_, ?_⟩
      · exact (add_nonneg (mul_nonneg hc (sq_nonneg K)) hD).trans (le_max_right _ _)
      · intro n
        cases n with
        | zero => exact le_max_left _ _
        | succ n =>
          have hw := next_weight (ht n) (hs n) b m (by dsimp [m,b]; omega)
          have h := absorb (ht n) (he n) hc (hr n) (hB n) (by dsimp [m]; omega)
          exact ((mul_le_mul_of_nonneg_left hw (he (n+1))).trans h).trans (le_max_right _ _)
  intro a
  obtain ⟨K,hK,ha⟩ := gain a
  exact ⟨K,hK,fun n => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ht n)
    (by omega : a ≤ 16+a)) (he n)).trans (ha n)⟩

#print axioms startup
#print axioms all_orders
#print axioms smoothed_step
#print axioms stays_and_starts
#print axioms guarded_startup
end Schlafli.NewtonGain
