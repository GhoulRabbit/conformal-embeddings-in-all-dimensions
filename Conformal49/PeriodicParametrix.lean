import Conformal49.RapidFourier
import Conformal49.TorusExtension
import Conformal49.FrequencySeries

/-! A parametrix on actual smooth sources. The missing constant Fourier
mode is a rank-one smoothing term and is kept explicitly in the remainder. -/
namespace Conformal49.PeriodicParametrix
open Set Filter Matrix TorusFourier FrequencyGrid OscillatoryEstimates
open RegularizedModes FrequencySeries Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev Sphere := Metric.sphere (0:E) 1
def angles (k : Mode) : Sphere := ⟨direction k,direction_unit k⟩
def tail (f : TorusFourier.Field) (k : Mode) : ℂ := if k=0 then 0 else coeff f k

theorem tail_bound (f : TorusFourier.Field) (k : Mode) : ‖tail f k‖ ≤ ‖coeff f k‖ := by
  by_cases h : k = 0 <;> simp [tail,h,norm_nonneg]

theorem rapid_tail (f : TorusFourier.Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) (s : ℕ) :
    Summable (fun k => ‖tail f k‖ * (radius k)^s) :=
  (RapidFourier.rapid f hf s).of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (radius_pos k).le _))
    (fun k => mul_le_mul_of_nonneg_right (tail_bound _ _) (pow_nonneg (radius_pos k).le _))

theorem source_identity (f : TorusFourier.Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) (v : E) (i : Fin 4) (x : E) :
    source angles radius (tail f) (v := v) i x = ((f (descend x)).re - (coeff f 0).re) * v i := by
  have full := RapidFourier.inversion f hf x
  have high := full.sub (hasSum_ite_eq (0:Mode) (coeff f 0))
  have h : HasSum (fun k => tail f k * oscillation (radius k) (((angles k : E) ⬝ᵥ x)))
      (f (descend x) - coeff f 0) := high.congr_fun fun k => by
    by_cases hz : k=0
    · subst k; simp [tail,UnitAddTorus.mFourier_zero]
    · simp [tail,hz,angles,wave_character hz]
  have real := ((h.mul_right (v i : ℂ)).mapL Complex.reCLM).tsum_eq
  change (∑' k, (tail f k * (oscillation (radius k) (((angles k:E) ⬝ᵥ x)) * (v i:ℂ))).re) = _
  refine (by simpa only [mul_assoc,Complex.reCLM_apply] using real : _ = ((f (descend x)-coeff f 0)*(v i:ℂ)).re).trans ?_
  simp [Complex.mul_re]

variable {G : E → W} {x₀ : E} {b : ℝ} {v : E} (a : Modes G x₀ b Sphere v)

def solution (f : TorusFourier.Field) := correction a angles radius (tail f)
def error (f : TorusFourier.Field) (i : Fin 4) (x : E) :=
  remainder a angles radius (tail f) i x - (coeff f 0).re * v i

theorem smooth_identity (f : TorusFourier.Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) :
    (∀ i, ContDiffOn ℝ ord (solution a f i) (Metric.ball x₀ b)) ∧
    ∀ x ∈ Metric.ball x₀ b, ∀ i, reducedOperator G (solution a f) x i =
      (f (descend x)).re * v i + error a f i x := by
  obtain ⟨sm,eq⟩ := rapid_solution a angles radius (tail f) radius_ge (rapid_tail f hf)
  refine ⟨sm,?_⟩
  intro x hx i
  rw [solution,eq x hx i,source_identity f hf,error]; ring

theorem tail_mass (f : TorusFourier.Field) {D : ℝ} (cap : ∀ k, ‖coeff f k‖ ≤ D) :
    Summable (fun k => ‖tail f k‖/(radius k)^8) ∧
    (∑' k, ‖tail f k‖/(radius k)^8) ≤ D * ∑' k, 1/(radius k)^8 := by
  have sm := inverse_summable.mul_left D
  have le (k : Mode) : ‖tail f k‖/(radius k)^8 ≤ D*(1/(radius k)^8) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right ((tail_bound f k).trans (cap k)) (pow_nonneg (radius_pos k).le _)
  have mass := sm.of_nonneg_of_le (fun k => div_nonneg (norm_nonneg _) (pow_nonneg (radius_pos k).le _)) le
  exact ⟨mass,by simpa only [tsum_mul_left] using mass.tsum_le_tsum le sm⟩

theorem error_smooth (f : TorusFourier.Field) (i : Fin 4) :
    ContDiffOn ℝ ord (error a f i) (Metric.ball x₀ b) :=
  ((smoothing_remainder a angles radius (tail f) radius_ge 8 (tail_mass f (coeff_sup f)).1 i).1).sub contDiffOn_const

theorem germ_identity {Ω : Set E} (op : IsOpen Ω) {f : E → ℂ} (hf : ContDiffOn ℝ ord f Ω)
    (hx : x₀ ∈ Ω) (hb : 0 < b) :
    ∃ F : TorusFourier.Field, (∀ i, ContDiffOn ℝ ord (solution a F i) (Metric.ball x₀ b)) ∧
      (∀ i, ContDiffOn ℝ ord (error a F i) (Metric.ball x₀ b)) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ i, reducedOperator G (solution a F) x i = (f x).re * v i + error a F i x := by
  obtain ⟨F,hF,matchF⟩ := TorusExtension.smooth_germ op hf hx
  obtain ⟨sol,eq⟩ := smooth_identity a F hF
  refine ⟨F,sol,error_smooth a F,?_⟩
  filter_upwards [matchF,Metric.ball_mem_nhds x₀ hb] with x ex hx i
  rw [eq x hx i,show F (descend x) = f x from ex]

end
end Conformal49.PeriodicParametrix
