import Conformal49.RayAmplitude
import Conformal49.TransportBox

/-! A smooth solution of the projected geometric transport equation on space.
Only a characteristic phase is given; the amplitude and correction are constructed. -/
namespace Conformal49.CharacteristicAmplitudes
open Set Filter Matrix Schlafli Schlafli.FourSymbolStability Schlafli.FourDimReconstruction
open CharacteristicReduction CharacteristicCharts CharacteristicTransport RayAmplitude
open scoped Topology
noncomputable section

theorem solve_on_phase {Ω : Set E} (op : IsOpen Ω) {G : E → W} {φ : E → ℝ} {f : E → X}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    (hφ : ContDiffOn ℝ ord φ Ω) (char : ∀ x ∈ Ω, (symbol G φ x).det = 0)
    (hf : ContDiffOn ℝ ord f Ω) {x₀ : E} (hx : x₀ ∈ Ω) (simple : drift G φ x₀ ≠ 0) (initial : ℝ) :
    ∃ (i j : I) (U : Set E) (α : E → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ord α U ∧ α x₀ = initial ∧
      (∀ x ∈ U, (symbol G φ x).adjugate i j ≠ 0 ∧
        scalarTransport G φ α i j x = left (symbol G φ x) i ⬝ᵥ f x) ∧
      (∀ k, ContDiffOn ℝ ord (correction G φ α i j f k) U) ∧
      ∀ {K : Set E}, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ∀ x ∈ K,
        ‖reducedOperator G (wave ω φ (times α (polar G φ i j)) (correction G φ α i j f)) x -
          sine ω φ x • f x‖ ≤ C / ω := by
  obtain ⟨i,j,nz⟩ := exists_cofactor simple
  obtain ⟨l,hl⟩ : ∃ l, drift G φ x₀ l ≠ 0 := by by_contra! h; exact simple (funext h)
  let d := drift G φ x₀ l
  let L : E →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) l
  have normalized : L (drift G φ x₀) = 1 := inv_mul_cancel₀ hl
  have entries (u v : I) : ContDiffOn ℝ ord (fun x => symbol G φ x u v) Ω :=
    pencil_entries (moving_coefficients_smooth op hg piv) (WaveOnPatch.differential_smooth op hφ) u v
  have near := (cofactor_smooth entries i j).contDiffAt (op.mem_nhds hx)
  have valid : {x | (symbol G φ x).adjugate i j ≠ 0} ∈ 𝓝 x₀ :=
    near.continuousAt.tendsto (isOpen_ne.mem_nhds nz)
  obtain ⟨V,sub,vo,xV⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds hx) valid)
  have subV : V ⊆ Ω := fun _ h => (sub h).1
  have cf (x : E) (h : x ∈ V) : (symbol G φ x).adjugate i j ≠ 0 := (sub h).2
  have cp (x : E) (h : x ∈ V) := piv x (subV h)
  have vel := drift_smooth vo (hg.mono subV) cp (hφ.mono subV)
  obtain ⟨ck,cs⟩ := coefficients_smooth vo (hg.mono subV) cp (hφ.mono subV) cf (hf.mono subV)
  obtain ⟨U,α,uo,xU,UV,sα,u₀,eqn⟩ :=
    TransportBox.local_solution vo vel ck cs xV L normalized initial
  have dom := UV.trans subV
  have cof (x : E) (h : x ∈ U) := cf x (UV h)
  have scalar (x : E) (h : x ∈ U) : scalarTransport G φ α i j x = left (symbol G φ x) i ⬝ᵥ f x := by
    have e := eqn x h
    rw [along_direction] at e
    change α x * damping G φ i j x + drift G φ x ⬝ᵥ differential α x = source G φ i f x
    linarith only [e,mul_comm (α x) (damping G φ i j x)]
  have regular (x : E) (h : x ∈ U) := piv x (dom h)
  refine ⟨i,j,U,α,uo,xU,dom,sα,u₀,fun x h => ⟨cof x h,scalar x h⟩,
    (WaveOnPatch.smooth_amplitudes uo (hg.mono dom) regular (hφ.mono dom) cof sα (hf.mono dom)).2,?_⟩
  exact fun comp sk => WaveOnPatch.uniform_residual uo (hg.mono dom) regular (hφ.mono dom)
    (fun x h => char x (dom h)) cof sα (hf.mono dom) scalar comp sk

end
end Conformal49.CharacteristicAmplitudes
