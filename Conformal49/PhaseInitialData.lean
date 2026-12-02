import Conformal49.CharacteristicRoot

/-! Smooth characteristic Cauchy data with exact tangential trace on a flat section. -/
namespace Conformal49.PhaseInitialData
open Matrix Set Filter Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open CharacteristicRoot CharacteristicReduction
open scoped Topology ContDiff

noncomputable section

/-- Prescribe a regular characteristic covector at the centre. On the initial section
normal to coordinate j, the resulting covector restricts to the differential of the
linear phase with slope ξ. The Hamilton velocity is uniformly transverse there. -/
theorem transverse_data {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {x₀ : E} (hx : x₀ ∈ Ω) (ξ : X)
    (char : polynomial (principalCoefficient G x₀,ξ) = 0)
    (simple : gradient (principalCoefficient G x₀,ξ) ≠ 0) :
    ∃ (j : I) (U : Set E) (P : E → X) (δ : ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ord P U ∧ P x₀ = ξ ∧ 0 < δ ∧ ∀ x ∈ U,
      polynomial (principalCoefficient G x,P x) = 0 ∧
      δ < |gradient (principalCoefficient G x,P x) j| ∧
      ∀ v : E, v j = 0 → P x ⬝ᵥ v = ξ ⬝ᵥ v := by
  let A := principalCoefficient G
  have sa := moving_coefficients_smooth op hg piv
  obtain ⟨j,r,V,J,nz,vo,mem,_,_,sr,center,zeros⟩ :=
    characteristic_sheet (A x₀) ξ char simple
  let q : E → Parameters := fun x => (A x,ξ)
  have sq : ContDiffOn ℝ ord q Ω := sa.prodMk contDiffOn_const
  let B := Ω ∩ q ⁻¹' V
  have bo : IsOpen B := sq.continuousOn.isOpen_inter_preimage op vo
  have xb : x₀ ∈ B := ⟨hx,mem⟩
  have rootSmooth : ContDiffOn ℝ ord (r ∘ q) B :=
    (sr.of_le le_top).comp (sq.mono inter_subset_left) (fun _ h => h.2)
  let P : E → X := fun x => Function.update ξ j (r (q x))
  have sp : ContDiffOn ℝ ord P B := by
    apply contDiffOn_pi.mpr
    intro k
    by_cases eq : k = j
    · subst k; simpa [P,Function.comp_def] using rootSmooth
    · simp only [P,Function.update_of_ne eq]; exact contDiffOn_const
  have initial : P x₀ = ξ := by
    dsimp [P,q]; rw [center,Function.update_eq_self]
  have pair := ((sa.mono (inter_subset_left (s := Ω) (t := q ⁻¹' V))).prodMk sp).continuousOn
  have vel : ContinuousAt (fun x => |gradient (A x,P x) j|) x₀ :=
    ((continuous_apply j).comp gradient_continuous).abs.continuousAt.comp
      (pair.continuousAt (bo.mem_nhds xb))
  let δ := |gradient (A x₀,ξ) j|/2
  have positive := abs_pos.mpr nz
  have gt : δ < |gradient (A x₀,P x₀) j| := by rw [initial]; exact half_lt_self positive
  obtain ⟨U,sub,uo,xu⟩ := mem_nhds_iff.mp (inter_mem (bo.mem_nhds xb) (vel.tendsto (Ioi_mem_nhds gt)))
  have ub : U ⊆ B := fun _ h => (sub h).1
  refine ⟨j,U,P,δ,uo,xu,ub.trans inter_subset_left,sp.mono ub,initial,half_pos positive,?_⟩
  intro x h
  have z := zeros (q x) (ub h).2
  refine ⟨(z.2 _ z.1).mpr rfl,(sub h).2,?_⟩
  intro v hv
  apply Finset.sum_congr rfl
  intro k _
  by_cases eq : k = j
  · subst k; simp [hv]
  · simp [P,Function.update_of_ne eq]
end
end Conformal49.PhaseInitialData
