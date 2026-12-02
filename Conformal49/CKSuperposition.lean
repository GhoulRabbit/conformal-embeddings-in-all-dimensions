import Conformal49.CKEvaluation

/-! Analytic superposition on the Banach space of weighted coefficients. -/
namespace Conformal49.CKSeries
noncomputable section
open Finset
open scoped Topology ENNReal
variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def multiplier {n : ℕ} (j : Fin n → Index ι) : ℝ := (∏ i, weight (j i)) / weight (∑ i, j i)
theorem multiplier_norm {n : ℕ} (j : Fin n → Index ι) : ‖multiplier j‖ ≤ 1 := by
  unfold multiplier
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (prod_nonneg fun i _ => (weight_pos (j i)).le)
    (weight_pos _).le)]
  exact (div_le_one (weight_pos _)).mpr (weight_sum j)

private def outerKernel {n : ℕ} (f : E [×n]→L[ℝ] F) (j : Fin n → Index ι) :
    E [×n]→L[ℝ] Space ι F := (singleL (∑ i, j i)).compContinuousMultilinearMap (multiplier j • f)

private theorem kernel_le {n : ℕ} (f : E [×n]→L[ℝ] F) (j : Fin n → Index ι) :
    ‖outerKernel f j‖ ≤ ‖f‖ := by
  unfold outerKernel
  apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
  have b : ‖multiplier j • f‖ ≤ ‖f‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg f)
    intro v
    change ‖multiplier j • f v‖ ≤ _
    rw [norm_smul]
    exact (by simpa using mul_le_mul_of_nonneg_right (multiplier_norm j) (norm_nonneg (f v)) :
      ‖multiplier j‖ * ‖f v‖ ≤ ‖f v‖).trans (f.le_opNorm v)
  simpa using mul_le_mul (norm_singleL (E:=F) (∑ i, j i)) b (norm_nonneg _) zero_le_one

def liftForm {n : ℕ} (f : E [×n]→L[ℝ] F) : (Space ι E) [×n]→L[ℝ] Space ι F :=
  extend (outerKernel f) ‖f‖ (kernel_le f)

theorem norm_liftForm {n : ℕ} (f : E [×n]→L[ℝ] F) :
    ‖liftForm (ι:=ι) f‖ ≤ ‖f‖ := norm_extend_le _ (norm_nonneg _) _

private theorem raw_sum {n : ℕ} (j : Fin n → Index ι) (p : ι → ℝ) :
    raw (∑ i, j i) p = ∏ i, raw (j i) p := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ,Fin.prod_univ_succ,raw_add,ih]

theorem evaluate_lift {n : ℕ} (f : E [×n]→L[ℝ] F) {p : ι → ℝ} (hp : p ∈ region ι)
    (a : Fin n → Space ι E) :
    evaluation p (liftForm f a) = f (fun i => evaluation p (a i)) := by
  let P := (evaluation (E:=F) p).compContinuousMultilinearMap (liftForm f)
  let Q := f.compContinuousLinearMap (fun _ : Fin n => evaluation (E:=E) p)
  suffices P = Q from DFunLike.congr_fun this a
  apply multi_ext
  intro j v
  change evaluation p (extend (outerKernel f) ‖f‖ (kernel_le f) _) =
    f (fun i => evaluation p (lp.single 1 (j i) (v i)))
  rw [extend_single]
  change evaluation (E:=F) p (lp.single 1 (∑ i, j i) (multiplier j • f v)) = _
  simp_rw [evaluation_single hp]
  rw [f.map_smul_univ,smul_smul]
  congr 1
  simp only [multiplier,monomial,raw_sum,prod_mul_distrib]
  field_simp [(weight_pos (∑ i, j i)).ne'] <;> ring

def liftSeries (P : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ (Space ι E) (Space ι F) := fun n => liftForm (P n)

theorem lift_radius (P : FormalMultilinearSeries ℝ E F) :
    P.radius ≤ (liftSeries (ι:=ι) P).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => norm_liftForm (P n))

/-- If the input sequence lies in the original Taylor radius, evaluation commutes
with analytic substitution at every point of the chosen spatial ball. -/
theorem evaluate_superpose (P : FormalMultilinearSeries ℝ E F) {p : ι → ℝ}
    (hp : p ∈ region ι) (a : Space ι E) (ha : a ∈ EMetric.ball 0 P.radius) :
    evaluation p ((liftSeries P).sum a) = P.sum (evaluation p a) := by
  have hpos : 0 < P.radius := (bot_le : 0 ≤ edist a 0).trans_lt ha
  have hs := ((liftSeries (ι:=ι) P).hasFPowerSeriesOnBall (hpos.trans_le (lift_radius P))).hasSum
    (EMetric.ball_subset_ball (lift_radius P) ha)
  have hh := (evaluation (E:=F) p).hasSum hs
  change HasSum (fun n => evaluation p (liftForm (P n) (fun _ => a)))
    (evaluation p ((liftSeries P).sum (0+a))) at hh
  simp only [zero_add,evaluate_lift _ hp] at hh
  exact hh.tsum_eq.symm

end
end Conformal49.CKSeries
