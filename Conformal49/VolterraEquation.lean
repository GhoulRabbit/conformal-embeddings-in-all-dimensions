import Conformal49.PathComposition
import Conformal49.TimeIntegration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A continuous linear ODE has a smooth solution operator on its entire
coefficient-path space. Factorial bounds on the iterates give an actual
two-sided inverse of the Volterra equation, even for large coefficients. -/
namespace Conformal49.VolterraEquation
open Set Filter MeasureTheory TimeIntegration PathComposition
open scoped Interval Topology ContDiff
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
abbrev End (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

def op (A : Paths (End V)) : End (Paths V) := integralOp.comp (applyField A)

theorem op_smooth : ContDiff ℝ ∞ (op (V := V)) := by
  have applyS : ContDiff ℝ ∞ (fun A : Paths (End V) => applyField A) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Paths (End V)) (F := End (Paths V))
      (applyFields (K := Time) (E := V) (F := V))
  exact contDiff_const.clm_comp applyS

theorem power_on_path (A : Paths (End V)) (n : ℕ) (u : Paths V) (s : Time) :
    ‖(((op A)^n) u) s‖ ≤ (s:ℝ)^n * (‖A‖^n/(n.factorial:ℝ)*‖u‖) := by
  induction n generalizing s with
  | zero => simpa using u.norm_coe_le_norm s
  | succ n ih =>
    let v := ((op A)^n) u
    let α := ‖A‖^n/(n.factorial:ℝ)*‖u‖
    have a0 : 0 ≤ α := by dsimp [α]; positivity
    let g (t : ℝ) := t^n * (‖A‖ * α)
    have sg : Continuous g := (continuous_id.pow n).mul continuous_const
    have point (t : Time) : ‖A t (v t)‖ ≤ g t := by
      have b := (A t).le_opNorm (v t)
      have ub := mul_le_mul (A.norm_coe_le_norm t) (ih t) (norm_nonneg _) (norm_nonneg _)
      apply (b.trans ub).trans_eq
      dsimp only [g,α]
      ring
    have bd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := (0:ℝ)) (b := (s:ℝ))
      (f := TimeIntegration.extend (applyField A v)) (g := g) (by
        apply (ae_restrict_mem measurableSet_uIoc).mono
        intro t ht
        rw [uIoc_of_le s.2.1] at ht
        have h : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.trans s.2.2⟩
        unfold TimeIntegration.extend; rw [projIcc_of_mem zero_le_one h]
        exact point ⟨t,h⟩) (sg.intervalIntegrable ..)
    rw [pow_succ'] 
    change ‖∫ t in (0:ℝ)..(s:ℝ), TimeIntegration.extend (applyField A v) t‖ ≤ _
    apply bd.trans_eq
    rw [show (∫ t in (0:ℝ)..(s:ℝ), g t) = ((s:ℝ)^(n+1)/(n+1))*(‖A‖*α) by
      dsimp only [g]; rw [intervalIntegral.integral_mul_const,integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero] ]
    have sn : 0 ≤ (s:ℝ) := s.2.1
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg sn _) (by positivity))
      (mul_nonneg (norm_nonneg A) a0)),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ ‖A‖]
    dsimp only [α]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem power_norm (A : Paths (End V)) (n : ℕ) : ‖(op A)^n‖ ≤ ‖A‖^n/(n.factorial:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (power_on_path A n u t).trans
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ t.2.1 t.2.2)

private theorem unit_of_summable_powers {R : Type} [NormedRing R] [CompleteSpace R] (L : R)
    (summ : Summable fun n : ℕ => L^n) : IsUnit (1-L) := by
  let S := ∑' n : ℕ, L^n
  have next := summ.tsum_eq_zero_add
  have l : S = 1+L*S := by
    dsimp only [S]
    rw [← summ.tsum_mul_left L]
    simpa only [pow_zero,← pow_succ'] using next
  have r : S = 1+S*L := by
    dsimp only [S]
    rw [← summ.tsum_mul_right L]
    simpa only [pow_zero,← pow_succ] using next
  refine ⟨⟨1-L,S,?_,?_⟩,rfl⟩
  · rw [sub_mul,one_mul,sub_eq_iff_eq_add]; exact l
  · rw [mul_sub,mul_one,sub_eq_iff_eq_add]; exact r

theorem invertible (A : Paths (End V)) : IsUnit (1-op A) :=
  unit_of_summable_powers _ (Summable.of_norm_bounded _ (Real.summable_pow_div_factorial ‖A‖) (power_norm A))

def solve (A : Paths (End V)) (u : Paths V) : Paths V := Ring.inverse (1-op A) u

theorem solve_smooth : ContDiff ℝ ∞ (fun z : Paths (End V) × Paths V => solve z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨b,hb⟩ := invertible z.1
  have sb := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) b
  rw [hb] at sb
  exact (sb.comp z (contDiffAt_const.sub ((op_smooth (V := V)).contDiffAt.comp z contDiffAt_fst))).clm_apply contDiffAt_snd

theorem equation (A : Paths (End V)) (u : Paths V) :
    solve A u = u + op A (solve A u) := by
  have h := congrArg (fun D : End (Paths V) => D u) (Ring.mul_inverse_cancel (1-op A) (invertible A))
  change solve A u - op A (solve A u) = u at h
  exact sub_eq_iff_eq_add.mp h

theorem unique (A : Paths (End V)) (u v : Paths V) (h : v = u + op A v) : v = solve A u := by
  have eqn : (1-op A) v = u := sub_eq_iff_eq_add.mpr h
  have id := congrArg (fun D : End (Paths V) => D v) (Ring.inverse_mul_cancel (1-op A) (invertible A))
  change Ring.inverse (1-op A) ((1-op A) v) = v at id
  rw [eqn] at id
  exact id.symm

end
end Conformal49.VolterraEquation
