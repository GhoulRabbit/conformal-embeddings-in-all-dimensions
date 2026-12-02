import Conformal49.IntegralJets
import Conformal49.ModeField
import Conformal49.WaveTail

/-! The normalized, time-integrated defect for the original geometric operator
gains an arbitrarily prescribed number of powers of the radial frequency. -/
namespace Conformal49.ModeDecay
open Set Filter Matrix MeasureTheory Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeHierarchy FiniteWaves OscillatoryEstimates
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
include op hg piv

theorem smooth_residual {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B)
    (l : ℂ) (n : ℕ) (i : Fin 4) : ContDiffOn ℝ ord (fun z => residual a (history a data n) l z i) a.domain := by
  let u := wave a data l n
  have su (j : Fin 4) : ContDiffOn ℝ ord (u j) a.domain := smooth_wave a op hg piv si l n j
  have law := a.laws op hg piv
  have sot := IntegratedWave.smooth_operator op hg piv a.openDomain (fun q hq => (law.2.2.2.2 q hq).1) su i
  have st := ((su i).fderiv_of_isOpen a.openDomain (m := ord) (by simp [ord])).clm_apply
    (contDiffOn_const (c := ((1,0) : TimePhase)))
  exact (sot.add (contDiffOn_const.mul st)).congr (fun z hz => (residual_identity a op hg piv si l n hz i).symm)

theorem error_jets {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B)
    {B : Set PhaseSpace} (bo : IsOpen B) {T : ℝ} (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ a.domain)
    {K : Set PhaseSpace} (compact : IsCompact K) (sub : K ⊆ B) (n s : ℕ) (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ s (fun q => ModeField.error a data T (frequency r) n q i) p‖ ≤ C * r^s / r^(n+1) := by
  let cyl := uIcc 0 T ×ˢ K
  have contained : cyl ⊆ a.domain := fun z hz => line z.2 (sub hz.2) z.1 hz.1
  obtain ⟨M,nn,bound⟩ := WaveTail.residual_jets a op hg piv si (isCompact_uIcc.prod compact) contained n s i
  refine ⟨|T| * M,mul_nonneg (abs_nonneg _) nn,?_⟩
  intro r hr p hp
  let l := frequency r
  let R (z : TimePhase) := residual a (history a data n) l z i
  have sr : ContDiffOn ℝ ord R a.domain := smooth_residual a op hg piv si l n i
  have sint := (ParameterIntegral.local_data a.openDomain sr (line p (sub hp))).1
  have mb := IntegralJets.norm_bound a.openDomain sr bo line s (sub hp) (C := M*r^(s+2))
    (by positivity) (fun t ht => bound r hr (t,p) ⟨ht,hp⟩)
  have identity : (fun q => ModeField.error a data T l n q i) = fun q => (l^(n+3))⁻¹ * ParameterIntegral.integral T R q := by
    funext q
    exact div_eq_inv_mul _ _
  rw [identity]
  apply (WaveTail.scaled_norm (sint.of_le (WithTop.coe_le_coe.mpr le_top)) _).trans
  apply (mul_le_mul_of_nonneg_left mb (norm_nonneg _)).trans_eq
  rw [norm_inv,norm_pow,show ‖l‖ = r from norm_frequency (by linarith)]
  have nz : r ≠ 0 := by linarith
  field_simp
  ring

end
end Conformal49.ModeDecay
