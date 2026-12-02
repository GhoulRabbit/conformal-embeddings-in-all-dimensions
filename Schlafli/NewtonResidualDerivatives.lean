import Schlafli.NewtonBackgroundGuard
import Schlafli.NewtonResidualInterpolation
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Schlafli.NewtonResidualDerivatives
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds NewtonPointwise UnitAddTorus
open scoped ContDiff BigOperators
noncomputable section

def read (f : Field) (x : P) := f (descend x)

theorem finite_bound (f : Field) (j : ℕ) (h : Summable (mass (j+3) (coeff f))) :
    Summable (fun k => weight k^j * ‖coeff f k‖) ∧
      ∑' k, weight k^j * ‖coeff f k‖ ≤ embeddingConstant * normAt (j+3) f := by
  have pos (k : Mode) : 0 ≤ weight k^j * ‖coeff f k‖ := mul_nonneg (pow_nonneg (weight_nonneg _) _) (norm_nonneg _)
  have fin := fun s => NewtonBackgroundGuard.finite_weighted s j f h
  have hs := summable_of_sum_le pos fin
  exact ⟨hs,hs.tsum_le_of_sum_le fin⟩

/-- Point evaluation of all derivatives of the very same full, untruncated
torus field. Weighted Fourier energy controls arbitrary original-coordinate
directions, retaining the three fixed Sobolev derivatives of the embedding. -/
theorem full (f : Field) (reg : ∀ j, Summable (mass j (coeff f))) (j : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ j (read f) x‖ ≤ (‖omega‖^j*embeddingConstant) * normAt (j+3) f := by
  let v (n : ℕ) (k : Mode) := ‖omega‖^n * (weight k^n * ‖coeff f k‖)
  have hs (n : ℕ) : Summable (v n) := ((finite_bound f n (reg _)).1).mul_left _
  have maj (n : ℕ) (k : Mode) (y : P) :
      ‖iteratedFDeriv ℝ n (term (coeff f k) k) y‖ ≤ v n k := by
    apply (term_bound _ _ _ _).trans_eq; dsimp [v]; ring
  have coeffs : Summable (fun k => coeff f k) :=
    (show Summable (fun k => ‖coeff f k‖) by simpa only [pow_zero,one_mul] using (finite_bound f 0 (reg _)).1).of_norm
  have eq : read f = fun y => ∑' k, term (coeff f k) k y := by
    funext y
    simpa only [read,term_eq,smul_eq_mul,coeff] using
      (hasSum_mFourier_series_apply_of_summable (d:=Fin 3) (f:=f) coeffs (descend y)).tsum_eq.symm
  have series := iteratedFDeriv_tsum (𝕜:=ℝ) (N:=(j:ℕ∞))
    (fun k => term_smooth (n:=(j:WithTop ℕ∞)) (coeff f k) k)
    (fun k _ => hs k) (fun k i y _ => maj k i y) (k:=j) le_rfl
  rw [eq,series]
  have sn := (hs j).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => maj j k x)
  calc
    _ ≤ _ := norm_tsum_le_tsum_norm sn
    _ ≤ _ := sn.tsum_le_tsum (fun k => maj j k x) (hs j)
    _ = ‖omega‖^j * (∑' k, weight k^j * ‖coeff f k‖) := by simp only [v,tsum_mul_left]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (finite_bound f j (reg _)).2 (by positivity)).trans_eq (mul_assoc _ _ _).symm

#print axioms full
end
end Schlafli.NewtonResidualDerivatives
