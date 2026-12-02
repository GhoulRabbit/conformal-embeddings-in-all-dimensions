import Conformal49.FiniteAtlasResponse
import Mathlib.Topology.MetricSpace.Contracting

/-! The continuous fixed point of the finite-depth response is smooth by
successive gains of one derivative on the same torus. -/
namespace Conformal49.FiniteDepthCorrector
open Set Filter TorusFourier TorusGate VectorParametrix PeriodicParametrix ModeAtlas
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology NNReal
noncomputable section

theorem fixed_point (R : Data → Data) (zero : R 0 = 0)
    (half : ∀ h k, ‖R h - R k‖ ≤ (1/2:ℝ)*‖h-k‖)
    (gain : ∀ n : ℕ, ∀ h : Data, (∀ j, ContDiff ℝ n (h j ∘ descend)) →
      ∀ j, ContDiff ℝ (n+1 : ℕ) (R h j ∘ descend))
    (f : Data) (sf : ∀ i, ContDiff ℝ ord (f i ∘ descend)) :
    ∃ h : Data, ‖h‖ ≤ 2*‖f‖ ∧ (∀ i, ContDiff ℝ ord (h i ∘ descend)) ∧ h + R h = f := by
  let T (h : Data) := f - R h
  have contr : ContractingWith (1/2:ℝ≥0) T := by
    refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul (fun h k => ?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    have diff : T h-T k = -(R h-R k) := by unfold T; abel
    rw [diff,norm_neg]
    simpa using half h k
  let h := ContractingWith.fixedPoint T contr
  have fix : f - R h = h := contr.fixedPoint_isFixedPt
  have low := half h 0
  rw [zero,sub_zero,sub_zero] at low
  have nb := norm_sub_le f (R h)
  rw [fix] at nb
  have e (i : Fin 4) : h i ∘ descend = fun x => f i (descend x)-R h i (descend x) :=
    funext fun x => (congrArg (fun k : Data => k i (descend x)) fix).symm
  have regular (n : ℕ) : ∀ i, ContDiff ℝ n (h i ∘ descend) := by
    induction n with
    | zero => exact fun i => contDiff_zero.mpr ((h i).continuous.comp PeriodicJets.quotient.continuous)
    | succ n ih =>
      intro i
      rw [e i]
      exact ((sf i).of_le (WithTop.coe_le_coe.mpr le_top)).sub (gain n h ih i)
  refine ⟨h,by linarith,fun i => contDiff_infty.mpr (fun n => regular n i),?_⟩
  exact eq_sub_iff_add_eq.mp fix.symm

variable {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)

theorem correct (d : BallChart.Chart x₀ a.inner) (χ : RF) (sc : ContDiff ℝ ord (χ ∘ descend))
    (small : ∀ h k, ‖FiniteAtlasResponse.response a op hg piv d χ h -
      FiniteAtlasResponse.response a op hg piv d χ k‖ ≤ (1/2:ℝ)*‖h-k‖)
    (f : Data) (sf : ∀ i, ContDiff ℝ ord (f i ∘ descend)) :
    ∃ h : Data, ‖h‖ ≤ 2*‖f‖ ∧ (∀ i, ContDiff ℝ ord (h i ∘ descend)) ∧
      h + FiniteAtlasResponse.response a op hg piv d χ h = f := by
  have zf : weighted χ 0 = 0 := by ext; simp [weighted]
  have zc (k : Mode) : coeff (0 : TorusFourier.Field) k = 0 := by
    simpa only [sub_self] using ParametrixContinuity.coeff_sub 0 0 k
  have zt (k : Mode) : tail (0 : TorusFourier.Field) k = 0 := by simp [tail,zc]
  have zero : FiniteAtlasResponse.response a op hg piv d χ 0 = 0 := by
    funext i; ext z
    change (∑ j, FiniteAtlasResponse.error a (unitVector j) (weighted χ 0) i (d.pos z)) = 0
    rw [zf]
    apply Finset.sum_eq_zero
    intro j _
    simp [FiniteAtlasResponse.error,FiniteDepthFourier.series,zt,zc]
  exact fixed_point _ zero small (fun _ h sh => FiniteAtlasResponse.response_gain a op hg piv d χ sc h sh) f sf

end
end Conformal49.FiniteDepthCorrector
