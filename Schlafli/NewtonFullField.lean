import Schlafli.NewtonBackgroundGuard
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Schlafli.NewtonFullField
open UnitAddTorus NewtonFourierTail NewtonTorusSmoothing NewtonPhysicalBounds NewtonPointwise
open scoped ContDiff
noncomputable section

def lifted (f : Field) (x : P) : ℂ := f (descend x)
def liftedReal (f : Field) : P→ℝ := Complex.reCLM ∘ lifted f
def size (f : Field) (j : ℕ) (k : Mode) := ‖omega‖^j * (weight k^j*‖coeff f k‖)

theorem l1 (f : Field) (j : ℕ) (reg : Summable (mass (j+3) (coeff f))) :
    Summable (fun k => weight k^j*‖coeff f k‖) :=
  summable_of_sum_le (fun k => mul_nonneg (pow_nonneg (weight_nonneg _) _) (norm_nonneg _))
    (fun s => NewtonBackgroundGuard.finite_weighted s j f reg)

theorem series (f : Field) (reg : Summable (mass 3 (coeff f))) :
    lifted f = fun x => ∑' k, term (coeff f k) k x := by
  have h : Summable (fun k => ‖coeff f k‖) := by simpa using l1 f 0 reg
  funext x
  have hs := hasSum_mFourier_series_apply_of_summable (d:=Fin 3) (f:=f) h.of_norm (descend x)
  simpa only [lifted,term_eq,coeff,smul_eq_mul] using hs.tsum_eq.symm

theorem smooth (f : Field) (reg : ∀ m, Summable (mass m (coeff f))) :
    ContDiff ℝ ∞ (lifted f) := by
  rw [series f (reg 3)]
  apply contDiff_tsum (v:=size f) (fun k => term_smooth _ _)
    (fun j _ => (l1 f j (reg _)).mul_left _) 
  intro j k x _
  exact (term_bound j _ k x).trans_eq (by unfold size; ring)

theorem bound (f : Field) (reg : ∀ m, Summable (mass m (coeff f))) (j : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ j (lifted f) x‖ ≤ ‖omega‖^j * (embeddingConstant*normAt (j+3) f) := by
  let F := fun k => term (coeff f k) k
  have hF (k) : ContDiff ℝ ∞ (F k) := term_smooth _ _
  have hu (j) : Summable (size f j) := (l1 f j (reg _)).mul_left _
  have major (q k x) : ‖iteratedFDeriv ℝ q (F k) x‖≤size f q k :=
    (term_bound q _ k x).trans_eq (by unfold size; ring)
  have valid (j : ℕ) : (j:ℕ∞) ≤ ⊤ := le_top
  have rep : lifted f=fun p => ∑' k,F k p := series f (reg 3)
  rw [rep,iteratedFDeriv_tsum (N:=⊤) hF (fun q _ => hu q) (fun q k p _ => major q k p) (valid j)]
  have summ := (hu j).of_nonneg_of_le (fun k => norm_nonneg _) (fun k => major j k x)
  refine (norm_tsum_le_tsum_norm summ).trans ((summ.tsum_le_tsum (fun k => major j k x) (hu j)).trans ?_)
  change ∑' k, ‖omega‖^j * (weight k^j*‖coeff f k‖) ≤ _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((l1 f j (reg _)).tsum_le_of_sum_le (fun s => NewtonBackgroundGuard.finite_weighted s j f (reg _))) (by positivity)

theorem real_smooth (f : Field) (reg : ∀ m, Summable (mass m (coeff f))) : ContDiff ℝ ∞ (liftedReal f) :=
  Complex.reCLM.contDiff.comp (smooth f reg)

theorem real_bound (f : Field) (reg : ∀ m, Summable (mass m (coeff f))) (j : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ j (liftedReal f) x‖ ≤ ‖omega‖^j * (embeddingConstant*normAt (j+3) f) := by
  rw [liftedReal,Complex.reCLM.iteratedFDeriv_comp_left ((smooth f reg).of_le (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))).contDiffAt le_rfl]
  refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  have hc : ‖Complex.reCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ((one_mul _).le.trans (bound f reg j x))

#print axioms real_smooth
#print axioms real_bound
end
end Schlafli.NewtonFullField
