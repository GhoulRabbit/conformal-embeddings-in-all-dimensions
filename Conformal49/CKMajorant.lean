import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A convergent scalar majorant for analytic quasilinear Cauchy systems.
For spatial sum z and scalar U, the equation
(1-z-bU) U_t = 1 + d b U_z is the normalized majorant equation.
A second result sends a quadratic coefficient recurrence in arbitrary
Banach space variables to a genuine analytic sum on a positive-radius ball. -/
namespace Conformal49.CKMajorant
open Set Filter
open scoped Topology ContDiff NNReal ENNReal
noncomputable section

def disc (c z t : ℝ) := (1-z)^2 - 4*c*t
def U (c z t : ℝ) := (1-z-Real.sqrt (disc c z t))/(2*c)

theorem analyticU (c : ℝ) {p : ℝ × ℝ} (h : 0 < disc c p.1 p.2) :
    AnalyticAt ℝ (fun y : ℝ × ℝ => U c y.1 y.2) p := by
  have D : ContDiffAt ℝ ω (fun y : ℝ × ℝ => disc c y.1 y.2) p := by
    unfold disc
    exact ((contDiffAt_const.sub contDiffAt_fst).pow 2).sub (contDiffAt_const.mul contDiffAt_snd)
  exact (((contDiffAt_const.sub contDiffAt_fst).sub (D.sqrt h.ne')).div_const _).analyticAt

theorem initial (c : ℝ) {z : ℝ} (hz : z < 1) : U c z 0 = 0 := by
  simp [U,disc,Real.sqrt_sq (sub_nonneg.mpr hz.le)]

theorem majorant_equation {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) {z t : ℝ}
    (h : 0 < disc ((d+1)*b/2) z t) :
    let c := (d+1)*b/2
    (1-z-b*U c z t) * deriv (U c z) t =
      1 + d*b*deriv (fun s => U c s t) z := by
  dsimp only
  let c := (d+1)*b/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hΔ : 0 < disc c z t := h
  have hs := (Real.sqrt_pos.mpr hΔ).ne'
  have ht : HasDerivAt (fun s => disc c z s) (0 - 4*c*1) t :=
    (hasDerivAt_const t _).sub ((hasDerivAt_id t).const_mul (4*c))
  have hz : HasDerivAt (fun s => disc c s t) (2*(1-z)^(2-1)*(0-1) - 0) z :=
    (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).pow 2).sub (hasDerivAt_const z _)
  have dt := (((hasDerivAt_const t (1-z)).sub (ht.sqrt hΔ.ne')).div_const (2*c)).deriv
  have dz := ((((hasDerivAt_const z 1).sub (hasDerivAt_id z)).sub (hz.sqrt hΔ.ne')).div_const (2*c)).deriv
  simp only [id_eq] at dz
  change (1-z-b*U c z t) * deriv (U c z) t = 1 + d*b*deriv (fun s => U c s t) z
  unfold U
  rw [dt,dz]
  simp only [Nat.reduceSub,pow_one]
  field_simp [hc.ne',hs]
  dsimp [c]
  ring

private theorem cat_monotone_step (n : ℕ) : catalan n ≤ catalan (n+1) := by
  rw [catalan_succ']
  simpa using (Finset.single_le_sum (f:=fun q : ℕ × ℕ => catalan q.1 * catalan q.2)
    (fun _ _ => Nat.zero_le _) (show (0,n) ∈ Finset.antidiagonal n by simp))

theorem cat_bound (n : ℕ) : catalan n ≤ 4^n := by
  rw [catalan_eq_centralBinom_div]
  apply (Nat.div_le_self _ _).trans
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.choose_le_two_pow (2*(n+1)) (n+1) (by omega)
    simpa [Nat.centralBinom,pow_mul] using h.le

/-- A quantitative quadratic majorant for the total-degree homogeneous coefficients. -/
theorem coefficient_bound (w : ℕ → ℝ) (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i) (h0 : w 0 ≤ A)
    (rec : ∀ n, w (n+1) ≤ B*w n +
      C * ∑ q ∈ Finset.antidiagonal n, w q.1 * w q.2) :
    ∀ n, w n ≤ A * (B+C*A)^n * catalan n := by
  let D := B+C*A
  have hD : 0 ≤ D := by dsimp [D]; positivity
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using h0
    | succ k =>
      have conv : (∑ q ∈ Finset.antidiagonal k, w q.1 * w q.2) ≤
          A^2 * D^k * (catalan (k+1) : ℝ) := by
        rw [catalan_succ',Nat.cast_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        have eq := Finset.mem_antidiagonal.mp hq
        have i := ih q.1 (by omega)
        have j := ih q.2 (by omega)
        calc
          _ ≤ (A*D^q.1*(catalan q.1:ℝ)) * (A*D^q.2*(catalan q.2:ℝ)) :=
            mul_le_mul i j (hw q.2) (by positivity)
          _ = _ := by rw [← eq, pow_add, Nat.cast_mul]; ring
      have hcat : (catalan k : ℝ) ≤ catalan (k+1) := by exact_mod_cast cat_monotone_step k
      have previous : w k ≤ A * D^k * (catalan (k+1) : ℝ) :=
        (ih k (by omega)).trans (mul_le_mul_of_nonneg_left hcat (by positivity))
      calc
        w (k+1) ≤ _ := rec k
        _ ≤ B * (A*D^k*(catalan (k+1):ℝ)) + C * (A^2*D^k*(catalan (k+1):ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left previous hB) (mul_le_mul_of_nonneg_left conv hC)
        _ = _ := by change _ = A * D^(k+1) * _; rw [pow_succ]; dsimp [D]; ring

/-- Turns the recurrence bound into an actual analytic multivariable sum.
The domain may be any real Banach-space input (including the space-time variables). -/
theorem analytic_sum_of_quadratic_recursion {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (p : FormalMultilinearSeries ℝ E V) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h0 : ‖p 0‖ ≤ A) (rec : ∀ n, ‖p (n+1)‖ ≤ B*‖p n‖ +
      C * ∑ q ∈ Finset.antidiagonal n, ‖p q.1‖ * ‖p q.2‖) :
    0 < p.radius ∧ HasFPowerSeriesOnBall p.sum p 0 p.radius := by
  let L := 4*(B+C*A)+1
  have hD : 0 ≤ B+C*A := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let r : ℝ≥0 := ⟨L⁻¹, (inv_pos.mpr hL).le⟩
  have rpos : (0 : ℝ≥0∞) < r := by
    exact ENNReal.coe_pos.mpr (show 0 < r from inv_pos.mpr hL)
  have hr := p.le_radius_of_bound (r:=r) A (fun n => by
    have coeff := coefficient_bound (fun j => ‖p j‖) A B C hA hB hC (fun j => norm_nonneg _) h0 rec n
    have cat : (catalan n : ℝ) ≤ 4^n := by exact_mod_cast cat_bound n
    have bound : ‖p n‖ ≤ A * L^n := calc
      _ ≤ _ := coeff
      _ ≤ A*(B+C*A)^n*(4:ℝ)^n := mul_le_mul_of_nonneg_left cat (by positivity)
      _ = A * (4*(B+C*A))^n := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; dsimp [L]; linarith
    change ‖p n‖ * (L⁻¹)^n ≤ A
    calc
      _ ≤ A*L^n*(L⁻¹)^n := mul_le_mul_of_nonneg_right bound (by positivity)
      _ = A := by rw [inv_pow]; field_simp [hL.ne'])
  exact ⟨rpos.trans_le hr,p.hasFPowerSeriesOnBall (rpos.trans_le hr)⟩

end
end Conformal49.CKMajorant
#print axioms Conformal49.CKMajorant.majorant_equation
#print axioms Conformal49.CKMajorant.analytic_sum_of_quadratic_recursion

