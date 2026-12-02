import Conformal49.FiniteDepthSummation
import Conformal49.LocalSeriesFinite
import Conformal49.PeriodicParametrix
import Conformal49.SeriesOperator

/-! Fourier summation for a fixed transport truncation. Control of n
derivatives of the source gives n+1 continuous derivatives of the defect.
The estimate separates the slow background scale from the source norm. -/
namespace Conformal49.FiniteDepthFourier
open Set Filter TorusFourier FrequencyGrid FiniteDepthSummation
open PeriodicParametrix SeriesOperator
open scoped ContDiff Topology
noncomputable section

theorem coefficients (f : TorusFourier.Field) {n : ℕ} (hf : ContDiff ℝ n (f ∘ descend))
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x, ‖iteratedFDeriv ℝ n (f ∘ descend) x‖ ≤ B) (k : Mode) :
    ‖coeff f k‖ * radius k^n ≤ max ‖f‖ B := by
  by_cases small : ‖angular k‖ ≤ 1
  · rw [radius,max_eq_left small,one_pow,mul_one]
    exact (coeff_sup _ _).trans (le_max_left _ _)
  · obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => ‖angular k i‖) Finset.univ_nonempty
    have en : ‖angular k‖ = ‖angular k i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _))) (norm_le_pi_norm _ _)
    have mult : ‖freq i k‖ = ‖angular k i‖ := by
      simp [freq,angular,vec,norm_mul,Real.norm_eq_abs,abs_mul,Real.pi_pos.le]
    rw [radius,max_eq_right (le_of_not_ge small),en,← mult,mul_comm]
    exact (PeriodicJets.finite_axis_coefficient f hf i k hB bound).trans (le_max_right _ _)

/-- A C^n lift of a torus field has a bounded top derivative, including n=0. -/
theorem periodic_top (f : TorusFourier.Field) {n : ℕ} (hf : ContDiff ℝ n (f ∘ descend)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ n (f ∘ descend) x‖ ≤ B := by
  let lift := Function.surjInv PeriodicJets.quotient.surjective
  let J := (iteratedFDeriv ℝ n (f ∘ descend)) ∘ lift
  have equal (x : X) : J (descend x) = iteratedFDeriv ℝ n (f ∘ descend) x := by
    have ok : descend (lift (descend x)) = descend x := Function.rightInverse_surjInv PeriodicJets.quotient.surjective _
    have same : (fun z : X => (f ∘ descend) (lift (descend x)+z)) = (fun z => (f ∘ descend) (x+z)) := by
      funext z
      simp only [Function.comp_apply,PeriodicJets.descend_add,ok]
    have e := congrArg (fun g : X → ℂ => iteratedFDeriv ℝ n g 0) same
    change iteratedFDeriv ℝ n (f ∘ descend) (lift (descend x)) = _
    simpa only [iteratedFDeriv_comp_add_left,add_zero] using e
  have jc : Continuous J := by
    apply PeriodicJets.quotient.continuous_comp_iff.mp
    change Continuous (fun x => J (descend x))
    simp_rw [equal]
    exact hf.continuous_iteratedFDeriv le_rfl
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn jc.continuousOn
  refine ⟨max 0 C,le_max_left ..,fun x => ?_⟩
  rw [← equal]
  exact (b _ (mem_univ _)).trans (le_max_right ..)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

def series (c : Mode → ℂ) (w : Mode → D → ℂ) (x : D) : ℝ :=
  ∑' k, (c k * w k x).re

/-- The estimate holds simultaneously up to order n+1, on the same domain.
A describes the derivatives of the unweighted waves. -/
theorem estimate {U : Set D} (uo : IsOpen U) (uc : IsPreconnected U)
    {w : Mode → D → ℂ} (sw : ∀ k, ContDiffOn ℝ ∞ (w k) U) {p : ℝ} (hp : 0 ≤ p)
    {n : ℕ} {A : ℕ → ℝ} (an : ∀ j, 0 ≤ A j)
    (waves : ∀ j ≤ n+1, ∀ k x, x ∈ U →
      ‖iteratedFDeriv ℝ j (w k) x‖ ≤ A j*(p+radius k)^j/radius k^9)
    {c : Mode → ℂ} {B₀ Bn : ℝ} (low : ∀ k, ‖c k‖ ≤ B₀)
    (high : ∀ k, ‖c k‖ * radius k^n ≤ Bn) :
    ContDiffOn ℝ (n+1 : ℕ) (series c w) U ∧
    ∀ j ≤ n+1, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (series c w) x‖ ≤
      A j*(2^j*(B₀*p^j+Bn)*latticeMass) := by
  let M (j : ℕ) (k : Mode) := A j * (‖c k‖*(p+radius k)^j/radius k^9)
  have sm (j : ℕ) (hj : j ≤ n+1) : Summable (M j) :=
    (mass_bound hp (fun k => norm_nonneg (c k)) hj low high).1.mul_left _
  let u (k : Mode) (x : D) := (c k * w k x).re
  have su (k : Mode) : ContDiffOn ℝ ∞ (u k) U :=
    (realWeight _).contDiff.comp_contDiffOn (sw k)
  have cap (j : ℕ) (hj : j ≤ n+1) (k : Mode) (x : D) (hx : x ∈ U) :
      ‖iteratedFDeriv ℝ j (u k) x‖ ≤ M j k := by
    have e := weighted_jets ((sw k).contDiffAt (uo.mem_nhds hx)) j (c k)
    apply e.trans ((mul_le_mul_of_nonneg_left (waves j hj k x hx) (norm_nonneg _)).trans_eq ?_)
    dsimp only [M]; ring
  refine ⟨LocalSeriesFinite.regular uo uc su sm cap,?_⟩
  intro j hj x hx
  apply (LocalSeriesFinite.jet_bound uo uc su sm cap hj hx).trans
  change (∑' k, A j * _) ≤ _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (mass_bound hp (fun k => norm_nonneg (c k)) hj low high).2 (an j)

end
end Conformal49.FiniteDepthFourier
