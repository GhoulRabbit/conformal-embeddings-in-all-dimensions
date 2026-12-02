import Conformal49.ParametrixContinuity
import Conformal49.PhysicalJetBounds

/-! Fixed-background estimates on the actual Fourier solution and smoothing
error. Constants are chosen before the source; the derivative loss in the
solution is independent of the requested order. -/
namespace Conformal49.FrequencyJetBounds
open Set Filter Matrix TorusFourier FrequencyGrid PeriodicParametrix RegularizedModes
open FrequencySeries SeriesOperator PhysicalJetBounds
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff
noncomputable section

private theorem sum_le {U : Set E} (uo : IsOpen U) (uc : IsPreconnected U) {f : Mode → E → ℝ}
    (sf : ∀ k, ContDiffOn ℝ ord (f k) U) {A : ℕ → Mode → ℝ} (sa : ∀ j, Summable (A j))
    (bound : ∀ j k x, x ∈ U → ‖iteratedFDeriv ℝ j (f k) x‖ ≤ A j k) (s : ℕ) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ s (fun y => ∑' k, f k y) x‖ ≤ ∑' k, A s k := by
  rw [LocalSeries.jets uo uc sf sa bound s hx]
  have sm := (sa s).of_nonneg_of_le (fun k => norm_nonneg _) (fun k => bound s k x hx)
  exact (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum (fun k => bound s k x hx) (sa s))

variable {G : E → W} {x₀ : E} {b : ℝ} {v : E} (a : Modes G x₀ b Sphere v)
private def L := ∑' k : Mode, 1/(radius k)^8
private theorem Lnn : 0 ≤ L := tsum_nonneg fun k => div_nonneg zero_le_one (pow_nonneg (radius_pos k).le _)

theorem solution_bound (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : TorusFourier.Field) (D : ℝ),
    ContDiff ℝ ord (f ∘ descend) → (∀ k, ‖coeff f k‖*(radius k)^(s+9) ≤ D) →
      ∀ i x, x ∈ Metric.ball x₀ b → ‖iteratedFDeriv ℝ s (solution a f i) x‖ ≤ C * D := by
  choose A nn bd using a.field_jets
  refine ⟨A s * L,mul_nonneg (nn _) Lnn,?_⟩
  intro f D hf cap i x hx
  let u (k : Mode) (y : E) := (tail f k * a.field (angles k) (radius k) i y).re
  have sm (k : Mode) : ContDiffOn ℝ ord (u k) (Metric.ball x₀ b) :=
    (realWeight _).contDiff.comp_contDiffOn (a.smooth _ _ (radius_ge k) i).1
  let M (j : ℕ) (k : Mode) := A j*(‖coeff f k‖*(radius k)^(j+1))
  have sum (j : ℕ) : Summable (M j) := (RapidFourier.rapid f hf (j+1)).mul_left _
  have bound (j : ℕ) (k : Mode) (y : E) (hy : y ∈ Metric.ball x₀ b) :
      ‖iteratedFDeriv ℝ j (u k) y‖ ≤ M j k := by
    have e := weighted_jets (((a.smooth (angles k) (radius k) (radius_ge k) i).1).contDiffAt (Metric.isOpen_ball.mem_nhds hy)) j (tail f k)
    apply e.trans ((mul_le_mul (tail_bound _ _) (bd j _ _ (radius_ge k) i y hy) (norm_nonneg _) (norm_nonneg _)).trans_eq ?_)
    dsimp only [M]; ring
  have est := sum_le Metric.isOpen_ball (convex_ball _ _).isPreconnected sm sum bound s hx
  have high (k : Mode) : M s k ≤ A s * (D * (1/(radius k)^8)) := by
    apply mul_le_mul_of_nonneg_left _ (nn s)
    rw [mul_one_div,le_div_iff₀ (pow_pos (radius_pos _) _),mul_assoc,← pow_add]
    exact cap k
  refine (est.trans ((sum s).tsum_le_tsum high ((inverse_summable.mul_left D).mul_left _))).trans_eq ?_
  rw [tsum_mul_left,tsum_mul_left]; dsimp only [L]; ring

theorem error_bound (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : TorusFourier.Field) (D : ℝ),
    (∀ k, ‖coeff f k‖ ≤ D) →
      ∀ i x, x ∈ Metric.ball x₀ b → ‖iteratedFDeriv ℝ s (error a f i) x‖ ≤ C*D := by
  rcases s with _ | s
  · simpa only [norm_iteratedFDeriv_zero] using ParametrixContinuity.error_bound a
  choose A nn bd using fun j => a.defect_jets j 8
  refine ⟨A (s+1)*L,mul_nonneg (nn _) Lnn,?_⟩
  intro f D cap i x hx
  let u (k : Mode) (y : E) := (tail f k * a.defect (angles k) (radius k) i y).re
  have su (k : Mode) : ContDiffOn ℝ ord (u k) (Metric.ball x₀ b) :=
    (realWeight _).contDiff.comp_contDiffOn (a.smooth _ _ (radius_ge k) i).2
  let M (m : ℕ) (k : Mode) := A m * (D * (1/(radius k)^8))
  have sm (m : ℕ) : Summable (M m) := (inverse_summable.mul_left D).mul_left _
  have bound (m : ℕ) (k : Mode) (y : E) (hy : y ∈ Metric.ball x₀ b) :
      ‖iteratedFDeriv ℝ m (u k) y‖ ≤ M m k := by
    have e := weighted_jets (((a.smooth (angles k) (radius k) (radius_ge k) i).2).contDiffAt (Metric.isOpen_ball.mem_nhds hy)) m (tail f k)
    have hd := (norm_nonneg _).trans (cap k)
    apply e.trans ((mul_le_mul ((tail_bound _ _).trans (cap k)) (bd m _ _ (radius_ge k) i y hy)
      (norm_nonneg _) hd).trans_eq ?_)
    dsimp only [M]; ring
  have est := sum_le Metric.isOpen_ball (convex_ball _ _).isPreconnected su sm bound (s+1) hx
  let R := remainder a angles radius (tail f) i
  let z := -(coeff f 0).re * v i
  have eqn : error a f i = R + (fun _ => z) := by
    funext y; dsimp [error,R,z]; ring
  have sr := ((smoothing_remainder a angles radius (tail f) radius_ge 8 (tail_mass f cap).1 i).1).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  rw [eqn,iteratedFDeriv_add_apply (sr.of_le (WithTop.coe_le_coe.mpr le_top)) contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero s),Pi.zero_apply,add_zero]
  apply est.trans_eq
  dsimp only [M,L]
  rw [tsum_mul_left,tsum_mul_left]
  ring

end
end Conformal49.FrequencyJetBounds
