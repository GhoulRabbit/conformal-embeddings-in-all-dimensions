import Conformal49.CKSummation
import Conformal49.CKMonomials
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Absolutely summable normalized coefficients evaluate as a jointly analytic series
of continuous linear operators; its values on individual monomials determine all
identities after differentiation as well. -/
namespace Conformal49.CKSeries
noncomputable section
open Finset Set Filter
open scoped Topology ENNReal NNReal ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Space (ι E : Type*) [NormedAddCommGroup E] := Seq (Index ι) E

private def piece (n : ℕ) (m : Index ι) :
    (ι → ℝ) [×n]→L[ℝ] (Space ι E →L[ℝ] E) :=
  if h : degree m = n then ((weight m) • monomialForm m h).smulRight (entry m) else 0

def evaluationSeries (ι E : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] : FormalMultilinearSeries ℝ (ι → ℝ) (Space ι E →L[ℝ] E) :=
  fun n => ∑ m ∈ (univ : Finset ι).piAntidiag n, piece n m

theorem evaluationSeries_bound (n : ℕ) :
    ‖evaluationSeries ι E n‖ ≤ (Fintype.card ι : ℝ)^n := by
  have e := (univ : Finset ι).sum_pow_eq_sum_piAntidiag (fun _ => (1:ℝ)) n
  have es : (∑ m ∈ (univ : Finset ι).piAntidiag n, weight m) = (Fintype.card ι : ℝ)^n := by
    simpa [weight] using e.symm
  unfold evaluationSeries
  refine (norm_sum_le ((univ : Finset ι).piAntidiag n) (piece (E:=E) n)).trans ?_
  rw [← es]
  apply sum_le_sum
  intro m hm
  have hd : degree m = n := (mem_piAntidiag.mp hm).1
  rw [piece,dif_pos hd,ContinuousMultilinearMap.norm_smulRight]
  have bound : ‖(weight m) • monomialForm m hd‖ ≤ weight m := by
    apply ContinuousMultilinearMap.opNorm_le_bound (weight_pos m).le
    intro v
    change ‖weight m * monomialForm m hd v‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (weight m),abs_of_pos (weight_pos m)]
    have positive : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun j _ => norm_nonneg (v j)
    have b := mul_le_mul_of_nonneg_right (norm_monomialForm m hd) positive
    rw [one_mul] at b
    exact mul_le_mul_of_nonneg_left (((monomialForm m hd).le_opNorm v).trans b) (weight_pos m).le
  simpa using mul_le_mul bound (norm_entry (E:=E) m) (norm_nonneg _) (weight_pos m).le

def scaleRadius (ι : Type*) [Fintype ι] : ℝ≥0 :=
  ⟨((Fintype.card ι : ℝ)+1)⁻¹, by positivity⟩

theorem scaleRadius_pos : 0 < (scaleRadius ι : ℝ≥0∞) :=
  ENNReal.coe_pos.mpr (show 0 < (scaleRadius ι : ℝ) by unfold scaleRadius; dsimp; positivity)

theorem evaluation_radius : (scaleRadius ι : ℝ≥0∞) ≤ (evaluationSeries ι E).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  change ‖evaluationSeries ι E n‖ * (((Fintype.card ι : ℝ)+1)⁻¹)^n ≤ 1
  calc
    _ ≤ (Fintype.card ι : ℝ)^n * (((Fintype.card ι : ℝ)+1)⁻¹)^n :=
      mul_le_mul_of_nonneg_right (evaluationSeries_bound n) (by positivity)
    _ = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ)+1))^n := by rw [div_eq_mul_inv,mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))

def region (ι : Type*) [Fintype ι] : Set (ι → ℝ) := EMetric.ball 0 (scaleRadius ι)
theorem region_open : IsOpen (region ι) := EMetric.isOpen_ball
theorem region_zero : (0 : ι → ℝ) ∈ region ι := EMetric.mem_ball_self scaleRadius_pos

def evaluation (p : ι → ℝ) : Space ι E →L[ℝ] E := (evaluationSeries ι E).sum p

theorem evaluation_analytic {p : ι → ℝ} (hp : p ∈ region ι) :
    AnalyticAt ℝ (evaluation (E:=E)) p := by
  have h := (evaluationSeries ι E).hasFPowerSeriesOnBall
    (scaleRadius_pos.trans_le (evaluation_radius (ι:=ι) (E:=E)))
  exact h.analyticOnNhd _ (by simpa using (EMetric.ball_subset_ball evaluation_radius hp))

private theorem coefficient_single (n : ℕ) (m : Index ι) (p : ι → ℝ) (v : E) :
    evaluationSeries ι E n (fun _ => p) (lp.single 1 m v) =
      if degree m = n then monomial m p • v else 0 := by
  classical
  simp only [evaluationSeries,ContinuousMultilinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  rw [sum_eq_single m]
  · by_cases h : degree m = n
    · simp [piece,h,monomial,monomialForm_apply,entry,smul_smul]
    · simp [piece,h]
  · intro k _ hk
    by_cases h : degree k = n <;> simp [piece,h,entry,Pi.single_eq_of_ne hk]
  · intro hm
    have hn : degree m ≠ n := fun h => hm (by simpa [mem_piAntidiag,degree] using h)
    simp [piece,hn]

theorem evaluation_single {p : ι → ℝ} (hp : p ∈ region ι) (m : Index ι) (v : E) :
    evaluation p (lp.single 1 m v) = monomial m p • v := by
  have h := (evaluationSeries ι E).hasFPowerSeriesOnBall
    (scaleRadius_pos.trans_le (evaluation_radius (ι:=ι) (E:=E)))
  have hs := h.hasSum (EMetric.ball_subset_ball evaluation_radius hp)
  have act := (ContinuousLinearMap.apply ℝ E (lp.single 1 m v : Space ι E)).hasSum hs
  simp only [zero_add,ContinuousLinearMap.apply_apply,coefficient_single] at act
  exact act.unique (by simpa only [eq_comm (a:=degree m)] using
    (hasSum_ite_eq (degree m) (monomial m p • v)))

end
end Conformal49.CKSeries
