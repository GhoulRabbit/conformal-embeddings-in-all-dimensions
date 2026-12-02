import Conformal49.PeriodicParametrix

/-! The smoothing error on the physical ball is linear over the reals and
bounded there by a single uniform bound on the Fourier coefficients. -/
namespace Conformal49.ParametrixContinuity
open Set Filter MeasureTheory Matrix UnitAddTorus TorusFourier FrequencyGrid
open RegularizedModes FrequencySeries PeriodicParametrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem coeff_sub (f g : TorusFourier.Field) (k : Mode) : coeff (f-g) k = coeff f k - coeff g k := by
  let m := mFourier (-k)
  have integr (h : TorusFourier.Field) : Integrable (fun z => m z * h z) (volume : Measure Torus) :=
    (m.continuous.mul h.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, m z * (f z - g z)) = (∫ z, m z * f z) - ∫ z, m z * g z
  simp_rw [mul_sub]; exact integral_sub (integr _) (integr _)

theorem tail_sub (f g : TorusFourier.Field) (k : Mode) : tail (f-g) k = tail f k - tail g k := by
  by_cases h : k = 0 <;> simp [tail,h,coeff_sub]

variable {G : E → W} {x₀ : E} {b : ℝ} {v : E} (a : Modes G x₀ b Sphere v)

private theorem point_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ k : Mode, ∀ i x, x ∈ Metric.ball x₀ b →
    ‖a.defect (angles k) (radius k) i x‖ ≤ A / (radius k)^8 := by
  obtain ⟨A,ha,bd⟩ := a.defect_jets 0 8
  exact ⟨A,ha,fun k i x hx => by simpa only [norm_iteratedFDeriv_zero] using bd (angles k) (radius k) (radius_ge k) i x hx⟩

private def term (f : TorusFourier.Field) (i : Fin 4) (x : E) (k : Mode) :=
  (tail f k * a.defect (angles k) (radius k) i x).re

private theorem term_bound {A : ℝ} (k : Mode) (i : Fin 4) (x : E)
    (bd : ‖a.defect (angles k) (radius k) i x‖ ≤ A/(radius k)^8) (f : TorusFourier.Field) :
    ‖term a f i x k‖ ≤ A * (‖tail f k‖/(radius k)^8) := by
  apply ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)).trans
  apply (mul_le_mul_of_nonneg_left bd (norm_nonneg _)).trans_eq
  ring

private theorem terms (f : TorusFourier.Field) (i : Fin 4) {x : E} (hx : x ∈ Metric.ball x₀ b) :
    Summable (fun k => ‖term a f i x k‖) := by
  obtain ⟨A,_,bd⟩ := point_bound a
  exact ((tail_mass f (coeff_sup f)).1.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => term_bound a k i x (bd k i x hx) f)

theorem error_sub (f g : TorusFourier.Field) (i : Fin 4) {x : E} (hx : x ∈ Metric.ball x₀ b) :
    error a (f-g) i x = error a f i x - error a g i x := by
  have e (k : Mode) : term a (f-g) i x k = term a f i x k - term a g i x k := by
    simp only [term,tail_sub,sub_mul,Complex.sub_re]
  change (∑' k, term a (f-g) i x k) - _ = ((∑' k, term a f i x k)-_) - ((∑' k, term a g i x k)-_)
  simp_rw [e]
  rw [((terms a f i hx).of_norm).tsum_sub ((terms a g i hx).of_norm),coeff_sub,Complex.sub_re]
  ring

def inverse_mass := ∑' k : Mode, 1/(radius k)^8

theorem inverse_mass_nonneg : 0 ≤ inverse_mass :=
  tsum_nonneg fun k => div_nonneg zero_le_one (pow_nonneg (radius_pos k).le _)

theorem error_bound_of_point_bound {A : ℝ} (ha : 0 ≤ A)
    (bd : ∀ k : Mode, ∀ i x, x ∈ Metric.ball x₀ b →
      ‖a.defect (angles k) (radius k) i x‖ ≤ A / (radius k)^8) :
    ∀ (f : TorusFourier.Field) (D : ℝ), (∀ k, ‖coeff f k‖ ≤ D) →
    ∀ i x, x ∈ Metric.ball x₀ b → ‖error a f i x‖ ≤ (A*inverse_mass+‖v‖) * D := by
  intro f D cap i x hx
  have pos := (norm_nonneg _).trans (cap 0)
  obtain ⟨mass,total⟩ := tail_mass f cap
  have dom := (terms a f i hx).tsum_le_tsum (fun k => term_bound a k i x (bd k i x hx) f) (mass.mul_left A)
  rw [tsum_mul_left] at dom
  have re := (Complex.abs_re_le_norm (coeff f 0)).trans (cap 0)
  have m := mul_le_mul re (norm_le_pi_norm v i) (norm_nonneg (v i)) pos
  have high := (norm_tsum_le_tsum_norm (terms a f i hx)).trans (dom.trans (mul_le_mul_of_nonneg_left total ha))
  change ‖(∑' k, term a f i x k) - (coeff f 0).re * v i‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add high m).trans_eq (by dsimp only [inverse_mass]; ring)

theorem error_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : TorusFourier.Field) (D : ℝ), (∀ k, ‖coeff f k‖ ≤ D) →
    ∀ i x, x ∈ Metric.ball x₀ b → ‖error a f i x‖ ≤ C * D := by
  obtain ⟨A,ha,bd⟩ := point_bound a
  exact ⟨A*inverse_mass+‖v‖,add_nonneg (mul_nonneg ha inverse_mass_nonneg) (norm_nonneg _),
    error_bound_of_point_bound a ha bd⟩

end
end Conformal49.ParametrixContinuity
