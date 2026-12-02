import Conformal49.FiniteDepthFourier
import Conformal49.VectorParametrix

/-! The actual residual of a single fixed, eight-level transport expansion
on a physical chart. Each application gains a derivative, also when the
input starts out merely continuous. The omitted zero mode is retained. -/
namespace Conformal49.FiniteAtlasResponse
open Set Filter TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open TorusGate VectorParametrix
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section

variable {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)

def error (v : E) (f : TorusFourier.Field) (i : Fin 4) (x : E) : ℝ :=
  FiniteDepthFourier.series (tail f) (fun k => a.defectAt v 8 (angles k) (radius k) i) x -
    (coeff f 0).re*v i

include op hg piv in
theorem gain (v : E) (f : TorusFourier.Field) {n : ℕ} (hf : ContDiff ℝ n (f ∘ descend))
    (i : Fin 4) : ContDiffOn ℝ (n+1 : ℕ) (error a v f i) (Metric.ball x₀ a.inner) := by
  obtain ⟨B,nn,bd⟩ := FiniteDepthFourier.periodic_top f hf
  choose A an waves using a.both_bounds op hg piv v 8
  let w (k : Mode) := a.defectAt v 8 (angles k) (radius k) i
  have sw (k : Mode) : ContDiffOn ℝ ord (w k) (Metric.ball x₀ a.inner) :=
    (a.smooth_pair op hg piv v 8 (angles k) (radius_ge k) i).2
  have high (k : Mode) : ‖tail f k‖ * radius k^n ≤ max ‖f‖ B :=
    (mul_le_mul_of_nonneg_right (tail_bound f k) (pow_nonneg (radius_pos k).le _)).trans
      (FiniteDepthFourier.coefficients f hf nn bd k)
  have cap (j : ℕ) (_ : j ≤ n+1) (k : Mode) (x : E) (hx : x ∈ Metric.ball x₀ a.inner) :
      ‖iteratedFDeriv ℝ j (w k) x‖ ≤ A j * (0+radius k)^j / radius k^9 := by
    simpa only [zero_add] using (waves j (angles k) (radius k) (radius_ge k) i x hx).2
  have h := FiniteDepthFourier.estimate Metric.isOpen_ball (convex_ball _ _).isPreconnected
    sw (le_rfl : (0:ℝ) ≤ 0) an cap (fun k => (tail_bound f k).trans (coeff_sup f k)) high
  exact h.1.sub contDiffOn_const

def combined (F : Inputs) (i : Fin 4) (x : E) := ∑ j, error a (unitVector j) (F j) i x

include op hg piv in
theorem combined_gain (F : Inputs) {n : ℕ} (sF : ∀ j, ContDiff ℝ n (F j ∘ descend)) (i : Fin 4) :
    ContDiffOn ℝ (n+1 : ℕ) (combined a F i) (Metric.ball x₀ a.inner) :=
  ContDiffOn.sum fun j _ => gain a op hg piv (unitVector j) (F j) (sF j) i

private theorem continuous_lift (f : TorusFourier.Field) : ContDiff ℝ 0 (f ∘ descend) :=
  contDiff_zero.mpr (f.continuous.comp PeriodicJets.quotient.continuous)

def response (d : BallChart.Chart x₀ a.inner) (χ : RF) (h : Data) : Data := fun i =>
  ⟨combined a (cut χ h) i ∘ d.pos,
    (combined_gain a op hg piv (cut χ h) (fun j => continuous_lift (cut χ h j)) i).continuousOn.comp_continuous
      d.continuous d.inside⟩

theorem response_gain (d : BallChart.Chart x₀ a.inner) (χ : RF)
    (sc : ContDiff ℝ ord (χ ∘ descend)) (h : Data) {n : ℕ} (sh : ∀ i, ContDiff ℝ n (h i ∘ descend))
    (i : Fin 4) : ContDiff ℝ (n+1 : ℕ) (response a op hg piv d χ h i ∘ descend) := by
  have si (j : Fin 4) : ContDiff ℝ n (cut χ h j ∘ descend) :=
    Complex.ofRealCLM.contDiff.comp ((sc.of_le (WithTop.coe_le_coe.mpr le_top)).mul (sh j))
  exact (combined_gain a op hg piv _ si i).comp_contDiff (d.smooth.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun x => d.inside (descend x))

end
end Conformal49.FiniteAtlasResponse
