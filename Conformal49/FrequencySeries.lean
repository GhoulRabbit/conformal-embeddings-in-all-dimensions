import Conformal49.RegularizedModes
import Conformal49.SeriesOperator

/-! Superposition for the original four equations. A rapidly decreasing
sequence produces a smooth correction, and the remainder even acts
smoothly on bounded coefficient sequences on a summable frequency grid. -/
namespace Conformal49.FrequencySeries
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open RegularizedModes OscillatoryEstimates SeriesOperator
open scoped Topology ContDiff
noncomputable section

variable {G : E → W} {x₀ : E} {b : ℝ} {K : Set E} {v : E} (a : Modes G x₀ b K v)
    {I : Type} (η : I → K) (r : I → ℝ) (c : I → ℂ)

def correction (i : Fin 4) (x : E) := ∑' k, (c k * a.field (η k) (r k) i x).re

def remainder (i : Fin 4) (x : E) := ∑' k, (c k * a.defect (η k) (r k) i x).re

def source (i : Fin 4) (x : E) := ∑' k, (c k * (oscillation (r k) (((η k:E) ⬝ᵥ x)) * (v i : ℂ))).re

variable (one : ∀ k, 1 ≤ r k)
include one

omit one in
theorem rapid_fields (F D : I → Fin 4 → E → ℂ)
    (sf : ∀ k i, ContDiffOn ℝ ord (F k i) (Metric.ball x₀ b))
    (identity : ∀ k (z : ℂ) x, x ∈ Metric.ball x₀ b → ∀ i,
      reducedOperator G (fun j y => (z * F k j y).re) x i =
        (z*(oscillation (r k) ((η k:E) ⬝ᵥ x) * (v i:ℂ) + D k i x)).re)
    (jets : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k i x, x ∈ Metric.ball x₀ b →
      ‖iteratedFDeriv ℝ s (F k i) x‖ ≤ C*(r k)^(s+1))
    (decay : ∀ s : ℕ, Summable (fun k => ‖c k‖ * (r k)^s)) :
    (∀ i, ContDiffOn ℝ ord (fun x => ∑' k, (c k*F k i x).re) (Metric.ball x₀ b)) ∧
    ∀ x ∈ Metric.ball x₀ b, ∀ i, reducedOperator G (fun j y => ∑' k, (c k*F k j y).re) x i =
      source η r c (v := v) i x + ∑' k, (c k*D k i x).re := by
  let U := Metric.ball x₀ b
  let u (k : I) (i : Fin 4) (x : E) := (c k * F k i x).re
  have su (k : I) (i : Fin 4) : ContDiffOn ℝ ord (u k i) U :=
    (realWeight (c k)).contDiff.comp_contDiffOn (sf k i)
  choose A pos bound using jets
  let M (s : ℕ) (k : I) := A s * (‖c k‖ * (r k)^(s+1))
  have sm (s : ℕ) : Summable (M s) := (decay (s+1)).mul_left _
  have bu (s : ℕ) (k : I) (i : Fin 4) (x : E) (hx : x ∈ U) : ‖iteratedFDeriv ℝ s (u k i) x‖ ≤ M s k := by
    have h := (sf k i).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    apply (weighted_jets h s (c k)).trans ((mul_le_mul_of_nonneg_left (bound s k i x hx) (norm_nonneg _)).trans_eq ?_)
    dsimp only [M]; ring
  refine ⟨fun i => LocalSeries.smooth_sum Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun k => su k i) sm
    (fun s k x hx => bu s k i x hx),?_⟩
  intro x hx i
  have res := commutes Metric.isOpen_ball (convex_ball _ _).isPreconnected u su sm bu G hx i
  let f (k : I) := (c k * (oscillation (r k) ((η k:E) ⬝ᵥ x) * (v i : ℂ))).re
  let e (k : I) := (c k * D k i x).re
  have total : Summable (fun k => ‖c k‖) := by simpa only [pow_zero,mul_one] using decay 0
  have src : Summable f := Summable.of_norm_bounded _ (total.mul_right ‖(v i : ℂ)‖) fun k => by
    dsimp only [f,Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_mul,norm_oscillation,one_mul]
  have eqn (k : I) : reducedOperator G (u k) x i = f k + e k := by
    rw [show reducedOperator G (u k) x i = _ from identity k (c k) x hx i]
    simp only [f,e,mul_add,Complex.add_re]
  have errs := res.sub src.hasSum
  have exactError : HasSum e (reducedOperator G (fun j y => ∑' k, (c k*F k j y).re) x i - ∑' k, f k) :=
    errs.congr_fun fun k => by
      change e k = reducedOperator G (u k) x i - f k
      rw [eqn,add_sub_cancel_left]
  have eq := exactError.tsum_eq
  change reducedOperator G (fun j y => ∑' k, (c k*F k j y).re) x i = (∑' k, f k) + ∑' k, e k
  linarith

theorem rapid_solution (decay : ∀ s : ℕ, Summable (fun k => ‖c k‖ * (r k)^s)) :
    (∀ i, ContDiffOn ℝ ord (correction a η r c i) (Metric.ball x₀ b)) ∧
    ∀ x ∈ Metric.ball x₀ b, ∀ i, reducedOperator G (correction a η r c) x i =
      source η r c (v := v) i x + remainder a η r c i x := by
  apply rapid_fields η r c (fun k => a.field (η k) (r k)) (fun k => a.defect (η k) (r k))
    (fun k i => (a.smooth _ _ (one k) i).1) (fun k => a.identity _ _ (one k)) _ decay
  intro s
  obtain ⟨C,cn,bnd⟩ := a.field_jets s
  exact ⟨C,cn,fun k => bnd _ _ (one k)⟩

theorem smoothing_remainder (d : ℕ) (mass : Summable (fun k => ‖c k‖ / (r k)^d)) (i : Fin 4) :
    ContDiffOn ℝ ord (remainder a η r c i) (Metric.ball x₀ b) ∧ ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.ball x₀ b, ‖iteratedFDeriv ℝ s (remainder a η r c i) x‖ ≤ C * ∑' k, ‖c k‖/(r k)^d := by
  let u (k : I) (x : E) := (c k * a.defect (η k) (r k) i x).re
  have su (k : I) : ContDiffOn ℝ ord (u k) (Metric.ball x₀ b) :=
    (realWeight (c k)).contDiff.comp_contDiffOn (a.smooth (η k) (r k) (one k) i).2
  choose A pos bound using fun s => a.defect_jets s d
  let M (s : ℕ) (k : I) := A s * (‖c k‖/(r k)^d)
  have count (s : ℕ) : Summable (M s) := mass.mul_left _
  have est (s : ℕ) (k : I) (x : E) (hx : x ∈ Metric.ball x₀ b) : ‖iteratedFDeriv ℝ s (u k) x‖ ≤ M s k := by
    have h := ((a.smooth (η k) (r k) (one k) i).2).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    apply (weighted_jets h s (c k)).trans ((mul_le_mul_of_nonneg_left (bound s _ _ (one k) i x hx) (norm_nonneg _)).trans_eq ?_)
    dsimp only [M]; ring
  refine ⟨LocalSeries.smooth_sum Metric.isOpen_ball (convex_ball _ _).isPreconnected su count est,?_⟩
  intro s
  refine ⟨A s,pos s,?_⟩
  intro x hx
  have same := LocalSeries.jets Metric.isOpen_ball (convex_ball _ _).isPreconnected su count est s hx
  change iteratedFDeriv ℝ s (remainder a η r c i) x = _ at same
  rw [same,← tsum_mul_left]
  have norms : Summable (fun k => ‖iteratedFDeriv ℝ s (u k) x‖) :=
    (count s).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => est s k x hx)
  exact (norm_tsum_le_tsum_norm norms).trans (norms.tsum_le_tsum (fun k => est s k x hx) (count s))

end
end Conformal49.FrequencySeries
