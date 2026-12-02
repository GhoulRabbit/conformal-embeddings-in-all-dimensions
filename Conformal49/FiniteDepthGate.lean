import Conformal49.FiniteDepthCorrector

/-! A common physical cutoff for the depth-eight atlas. Its contraction
constant depends only on a zeroth-order bound on the residual packets, so
the cutoff may be fixed before choosing the varying background. -/
namespace Conformal49.FiniteDepthGate
open Set Filter TorusFourier FrequencyGrid ModeAtlas PeriodicParametrix TorusGate
open VectorParametrix ParametrixContinuity
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section

private def value (v : ℝ) (w : Mode → ℂ) (f : TorusFourier.Field) :=
  (∑' k, (tail f k*w k).re) - (coeff f 0).re*v

private theorem series_bound {A : ℝ} (an : 0 ≤ A) {w : Mode → ℂ}
    (bd : ∀ k, ‖w k‖ ≤ A/radius k^8) (f : TorusFourier.Field) {C : ℝ}
    (cap : ∀ k, ‖coeff f k‖ ≤ C) :
    Summable (fun k => ‖(tail f k * w k).re‖) ∧
      (∑' k, ‖(tail f k * w k).re‖) ≤ (A*inverse_mass)*C := by
  obtain ⟨m,s⟩ := tail_mass f cap
  have one (k : Mode) : ‖(tail f k*w k).re‖ ≤ A*(‖tail f k‖/radius k^8) := by
    apply ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)).trans
    exact (mul_le_mul_of_nonneg_left (bd k) (norm_nonneg _)).trans_eq (by ring)
  have summ := (m.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) one
  refine ⟨summ,(summ.tsum_le_tsum one (m.mul_left A)).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left s an).trans_eq (by unfold inverse_mass; ring)

private theorem difference {A : ℝ} (an : 0 ≤ A) (v : ℝ) {w : Mode → ℂ}
    (bd : ∀ k, ‖w k‖ ≤ A/radius k^8) (f g : TorusFourier.Field) {C : ℝ}
    (cap : ∀ k, ‖coeff (f-g) k‖ ≤ C) :
    ‖value v w f-value v w g‖ ≤ (A*inverse_mass+‖v‖)*C := by
  have hs (h : TorusFourier.Field) := (series_bound an bd h (coeff_sup h)).1.of_norm
  have sub : value v w (f-g) = value v w f-value v w g := by
    simp only [value,tail_sub,sub_mul,Complex.sub_re,coeff_sub]
    rw [(hs f).tsum_sub (hs g)]
    ring
  rw [← sub]
  have h := series_bound an bd (f-g) cap
  have lo := (Complex.abs_re_le_norm (coeff (f-g) 0)).trans (cap 0)
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add ((norm_tsum_le_tsum_norm h.1).trans h.2)
    (mul_le_mul_of_nonneg_right lo (norm_nonneg v))).trans_eq (by ring)

theorem common (x₀ : E) (b A : ℝ) (an : 0 ≤ A) :
    ∃ χ : RF, ContDiff ℝ ord (χ ∘ descend) ∧
      (χ : Torus → ℝ) =ᶠ[𝓝 (descend x₀)] (fun _ => 1) ∧
      ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere) (_ : a.inner = b)
        (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
        (d : BallChart.Chart x₀ a.inner),
      (∀ j (k : Mode) i x, x ∈ Metric.ball x₀ a.inner →
        ‖a.defectAt (unitVector j) 8 (angles k) (radius k) i x‖ ≤ A/radius k^8) →
      ∀ h l : Data, ‖FiniteAtlasResponse.response a op hg piv d χ h -
        FiniteAtlasResponse.response a op hg piv d χ l‖ ≤ (1/2:ℝ)*‖h-l‖ := by
  let C (j : Fin 4) := A*inverse_mass+‖unitVector j‖
  have cn (j : Fin 4) : 0 ≤ C j := add_nonneg (mul_nonneg an inverse_mass_nonneg) (norm_nonneg _)
  let S := ∑ j, C j
  have sn : 0 ≤ S := Finset.sum_nonneg (fun j _ => cn j)
  let δ := 1/(2*(1+S))
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨χ,sc,near,cap⟩ := TorusGate.small (descend x₀) dp
  refine ⟨χ,sc,near,?_⟩
  intro Ω G a _ op hg piv d bd h l
  have nn : 0 ≤ (1/2:ℝ)*‖h-l‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg nn).mpr; intro i
  apply (ContinuousMap.norm_le _ nn).mpr; intro z
  have D (j : Fin 4) (k : Mode) : ‖coeff (cut χ h j-cut χ l j) k‖ ≤ δ*‖h-l‖ := by
    change ‖coeff (weighted χ (h j)-weighted χ (l j)) k‖ ≤ _
    rw [← weighted_sub]
    exact (cap _ k).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (h-l) j) dp.le)
  have est (j : Fin 4) :
      ‖FiniteAtlasResponse.error a (unitVector j) (cut χ h j) i (d.pos z) -
       FiniteAtlasResponse.error a (unitVector j) (cut χ l j) i (d.pos z)‖ ≤ C j*(δ*‖h-l‖) := by
    apply (difference an (unitVector j i) (fun k => bd j k i _ (d.inside z)) _ _ (D j)).trans
    exact mul_le_mul_of_nonneg_right (add_le_add_left (norm_le_pi_norm (unitVector j) i) _) (by positivity)
  change ‖(∑ j, FiniteAtlasResponse.error a (unitVector j) (cut χ h j) i (d.pos z)) -
    ∑ j, FiniteAtlasResponse.error a (unitVector j) (cut χ l j) i (d.pos z)‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => est j).trans ?_)
  rw [← Finset.sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change S * (1/(2*(1+S))) ≤ 1/2
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end
end Conformal49.FiniteDepthGate
