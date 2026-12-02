import Conformal49.CharacteristicCharts
import Conformal49.CharacteristicTransport

/-! Smooth moving amplitudes, and a uniform estimate on every compact subpatch. -/
namespace Conformal49.WaveOnPatch

open Set Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open CharacteristicCharts CharacteristicReduction CharacteristicTransport
open scoped Topology

noncomputable section
variable {Ω : Set E} {G : E → W} {φ α : E → ℝ} {f : E → X} {i j : I}

theorem differential_smooth (op : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ord u Ω) :
    ContDiffOn ℝ ord (differential u) Ω :=
  contDiffOn_pi.mpr fun k => DirectionalJetWords.dir_smooth op hu (axis k)

theorem operator_smooth (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {V : Field} (hv : ∀ k, ContDiffOn ℝ ord (V k) Ω) :
    ContDiffOn ℝ ord (reducedOperator G V) Ω := by
  have deriv (u v : I) : ContDiffOn ℝ ord (fun x => symGradient V x u v) Ω :=
    ((DirectionalJetWords.dir_smooth op (hv u) (axis v)).add
      (DirectionalJetWords.dir_smooth op (hv v) (axis u))).div_const 2
  let s (x : E) := Fin.append (fun u => V u x) (fun v => symGradient V x (sliceI v) (sliceJ v))
  have hs (k : Fin 10) : ContDiffOn ℝ ord (fun x => s x k) Ω := by
    refine Fin.addCases (m := 4) (n := 6) (fun l => ?_) (fun l => ?_) k
    · simpa [s] using hv l
    · simpa [s] using deriv (sliceI l) (sliceJ l)
  apply contDiffOn_pi.mpr
  intro l
  change ContDiffOn ℝ ord (fun x => (∑ k, (remaining G x * (pivot G x)⁻¹) l k * s x k) -
    symGradient V x l 3) Ω
  exact (ContDiffOn.sum (fun k _ => (elimination_smooth op hg piv l k).mul (hs k))).sub (deriv l 3)

theorem smooth_amplitudes (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) (hφ : ContDiffOn ℝ ord φ Ω)
    (cof : ∀ x ∈ Ω, (symbol G φ x).adjugate i j ≠ 0)
    (ha : ContDiffOn ℝ ord α Ω) (hf : ContDiffOn ℝ ord f Ω) :
    (∀ k, ContDiffOn ℝ ord (polar G φ i j k) Ω) ∧
    (∀ k, ContDiffOn ℝ ord (correction G φ α i j f k) Ω) := by
  have entries (u v : I) : ContDiffOn ℝ ord (fun x => symbol G φ x u v) Ω :=
    pencil_entries (moving_coefficients_smooth op hg piv) (differential_smooth op hφ) u v
  have hr := (polarizations_smooth entries cof).1
  have hR (k : I) : ContDiffOn ℝ ord (polar G φ i j k) Ω := contDiffOn_pi.mp hr k
  exact ⟨hR,contDiffOn_pi.mp (correct_smooth entries cof (hf.sub
    (operator_smooth op hg piv (V := times α (polar G φ i j)) (fun k => ha.mul (hR k)))))⟩

/-- For a given eikonal phase and a solution of its scalar transport equation,
all correctors are smooth and the four-component error is uniformly bounded
by a fixed constant divided by frequency on any compact subset of the patch. -/
theorem uniform_residual (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) (hφ : ContDiffOn ℝ ord φ Ω)
    (char : ∀ x ∈ Ω, (symbol G φ x).det = 0) (cof : ∀ x ∈ Ω, (symbol G φ x).adjugate i j ≠ 0)
    (ha : ContDiffOn ℝ ord α Ω) (hf : ContDiffOn ℝ ord f Ω)
    (transport : ∀ x ∈ Ω, scalarTransport G φ α i j x = left (symbol G φ x) i ⬝ᵥ f x)
    {K : Set E} (compact : IsCompact K) (inside : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : ℝ, 0 < ω → ∀ x ∈ K,
      ‖reducedOperator G (wave ω φ (times α (polar G φ i j)) (correction G φ α i j f)) x -
        sine ω φ x • f x‖ ≤ C / ω := by
  obtain ⟨hr,hb⟩ := smooth_amplitudes op hg piv hφ cof ha hf
  have cont := (operator_smooth op hg piv hb).continuousOn.norm.mono inside
  obtain ⟨M,hM⟩ := compact.bddAbove_image cont
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro ω hp x hx
  have hx' := inside hx
  have diff {v : E → ℝ} (vsm : ContDiffOn ℝ ord v Ω) : DifferentiableAt ℝ v x :=
    (vsm.contDiffAt (op.mem_nhds hx')).differentiableAt (by simp [ord])
  exact (geometric_wave_bound G φ α i j f x (char x hx') (cof x hx') (diff hφ) (diff ha)
    (fun k => diff (hr k)) (fun k => diff (hb k)) (transport x hx') hp).trans
    (div_le_div_of_nonneg_right ((hM ⟨x,hx,rfl⟩).trans (le_max_right 0 M)) hp.le)

end
end Conformal49.WaveOnPatch
