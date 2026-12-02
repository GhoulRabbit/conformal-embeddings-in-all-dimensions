import Conformal49.LocalSeries
import Conformal49.OperatorEntries

/-! The actual first-order geometric operator commutes with a smooth series
on its open ball. Complex scalar coefficients are allowed before restriction
to real fields. -/
namespace Conformal49.SeriesOperator
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open OperatorEntries
open scoped Topology ContDiff
noncomputable section

def realWeight (c : ℂ) : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c)

theorem weighted_jets {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → ℂ} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (s : ℕ) (c : ℂ) :
    ‖iteratedFDeriv ℝ s (fun y => (c*f y).re) x‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ s f x‖ := by
  have op : ‖realWeight c‖ ≤ ‖c‖ := (realWeight c).opNorm_le_bound (norm_nonneg _) fun z =>
    (Complex.abs_re_le_norm (c*z)).trans_eq (norm_mul c z)
  change ‖iteratedFDeriv ℝ s (realWeight c ∘ f) x‖ ≤ _
  rw [(realWeight c).iteratedFDeriv_comp_left hf (WithTop.coe_le_coe.mpr le_top)]
  exact ((realWeight c).norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_right op (norm_nonneg _))

variable {I : Type} {U : Set E} (uo : IsOpen U) (uc : IsPreconnected U)
    (u : I → Fin 4 → E → ℝ) (su : ∀ k j, ContDiffOn ℝ ord (u k j) U)
    {M : ℕ → I → ℝ} (mass : ∀ s, Summable (M s))
    (bound : ∀ s k j x, x ∈ U → ‖iteratedFDeriv ℝ s (u k j) x‖ ≤ M s k)
include uo uc su mass bound

theorem commutes (G : E → W) {x : E} (hx : x ∈ U) (i : Fin 4) :
    HasSum (fun k => reducedOperator G (u k) x i) (reducedOperator G (fun j y => ∑' k, u k j y) x i) := by
  have d (j : Fin 4) := LocalSeries.first uo uc (fun k => su k j) mass (fun s k y hy => bound s k j y hy) hx
  have vs (j : Fin 4) : Summable (fun k => u k j x) :=
    Summable.of_norm_bounded _ (mass 0) (fun k => by simpa only [norm_iteratedFDeriv_zero] using bound 0 k j x hx)
  have ds (j : Fin 4) : Summable (fun k => fderiv ℝ (u k j) x) :=
    Summable.of_norm_bounded _ (mass 1) (fun k => by simpa only [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] using bound 1 k j x hx)
  let b (j : Fin 4) := reducedOperator G (basis j) x i
  let A (j : Fin 4) := principalCoefficient G x i j
  have row (j : Fin 4) : HasSum (fun k => b j * u k j x + fderiv ℝ (u k j) x (A j))
      (b j * (∑' k, u k j x) + fderiv ℝ (fun y => ∑' k, u k j y) x (A j)) := by
    rw [(d j).fderiv]
    exact ((vs j).hasSum.mul_left (b j)).add ((ContinuousLinearMap.apply ℝ ℝ (A j)).hasSum (ds j).hasSum)
  rw [spatial_form G _ (fun j => (d j).differentiableAt)]
  exact (hasSum_sum (s := Finset.univ) (fun j _ => row j)).congr_fun fun k =>
    spatial_form G _ (fun j => ((su k j).contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp [ord])) i

end
end Conformal49.SeriesOperator
