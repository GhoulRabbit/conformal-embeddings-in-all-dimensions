import Schlafli.FourReducedMetricOperator
import Schlafli.FourSymbolStability

namespace Schlafli.FourDimReconstruction
open Matrix
open scoped Topology
noncomputable section

/-- All four symmetric coefficient matrices depend smoothly on position wherever the
ten-row chart is invertible. This uses the actual derivatives of the background immersion. -/
theorem moving_coefficients_smooth {Ω : Set E} (op : IsOpen Ω) {F : E → W}
    (hf : ContDiffOn ℝ ord F Ω) (hinv : ∀ x ∈ Ω, (pivot F x).det ≠ 0) :
    ContDiffOn ℝ ord (principalCoefficient F) Ω := by
  refine contDiffOn_pi.mpr (fun l => contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => ?_)))
  let S : Matrix (Fin 4) (Fin 4) ℝ := fun p q =>
    (axis i p * axis j q + axis i q * axis j p)/2
  let v : Fin 10 → ℝ := Fin.append (0 : Fin 4 → ℝ) (fun k => S (sliceI k) (sliceJ k))
  change ContDiffOn ℝ ord (fun x => (∑ k, (remaining F x * (pivot F x)⁻¹) l k * v k) - S l 3) Ω
  exact (ContDiffOn.sum (fun k _ => (elimination_smooth op hf hinv l k).mul contDiffOn_const)).sub
    contDiffOn_const

/-- The general pencil used by the characteristic estimates acts exactly as the symbol of
the actual reduced metric equation, with its current, spatially varying coefficients. -/
theorem moving_pencil_action (F : E → W) (x ξ v : E) :
    FourSymbolStability.pencil (principalCoefficient F x) ξ *ᵥ v = reducedSymbol F x ξ v := by
  funext l
  rw [reducedSymbol_coefficients]
  change (∑ i, (∑ j, principalCoefficient F x l i j * ξ j) * v i) = _
  simp_rw [Finset.sum_mul]

/-- The actual moving characteristic determinant is smooth jointly in position and frequency. -/
theorem moving_determinant_smooth {Ω : Set E} (op : IsOpen Ω) {F : E → W}
    (hf : ContDiffOn ℝ ord F Ω) (hinv : ∀ x ∈ Ω, (pivot F x).det ≠ 0) :
    ContDiffOn ℝ ord
      (fun z : E × E => (FourSymbolStability.pencil (principalCoefficient F z.1) z.2).det)
      (Ω ×ˢ Set.univ) := by
  apply PivotRegularity.determinant_on
  intro l i
  apply ContDiffOn.sum
  intro j _
  have ha := contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
    (moving_coefficients_smooth op hf hinv) l) i) j
  exact (ha.comp contDiff_fst.contDiffOn (fun _ h => h.1)).mul
    ((contDiff_pi.mp (contDiff_snd : ContDiff ℝ ord (Prod.snd : E × E → E)) j).contDiffOn)

end
end Schlafli.FourDimReconstruction
