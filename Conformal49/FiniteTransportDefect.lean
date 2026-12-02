import Conformal49.TransportSolutionFamilies
import Conformal49.ModeDecay

/-! A single finite number of derivatives of a moving background controls
the full time-integrated finite-depth defect, uniformly in the direction,
the radial frequency, and all four output coordinates. -/
namespace Conformal49.FiniteTransportDefect
open Set Filter Metric Matrix MeasureTheory Schlafli.FourDimReconstruction
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeHierarchy AmplitudeJets FiniteWaves
open OscillatoryEstimates FiniteFamilyBounds MovingFamilyJets BackgroundChartFamily
open ReferenceRays (PhaseSpace)
open scoped ContDiff Topology Interval
noncomputable section
set_option maxHeartbeats 600000

private def tail {Ω : Set E} {G : E → W} {p : PhaseSpace} (a : Solver Ω G p)
    (h : History) (z : TimePhase) : E × E × E :=
  let P := part G (phase a.chart)
  (P 2 h.1 z + P 1 h.2.1 z + P 0 h.2.2 z, P 1 h.1 z + P 0 h.2.1 z, P 0 h.1 z)

private theorem oscillatory_bound (t : ℝ) {r M A B C : ℝ} (hr : 1 ≤ r) (mn : 0 ≤ M)
    (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M) (hc : ‖C‖ ≤ M) :
    ‖oscillation r t * ((frequency r)^2*(A:ℂ)+frequency r*(B:ℂ)+(C:ℂ))‖ ≤ (3*M)*r^2 := by
  have rp := zero_le_one.trans hr
  rw [norm_mul,norm_oscillation,one_mul]
  calc
    _ ≤ (‖(frequency r)^2*(A:ℂ)‖+‖frequency r*(B:ℂ)‖)+‖(C:ℂ)‖ :=
      (norm_add_le ..).trans (add_le_add_right (norm_add_le ..) _)
    _ ≤ r^2*M + r*M + M := by
      simp only [norm_mul,norm_pow,norm_frequency rp,Complex.norm_real]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hb rp)) hc
    _ ≤ (3*M)*r^2 := by
      have sq : r ≤ r^2 := by simpa using (pow_le_pow_right₀ hr (show 1 ≤ 2 by decide))
      have one : 1 ≤ r^2 := one_le_pow₀ hr
      nlinarith only [mul_le_mul_of_nonneg_right sq mn,mul_le_mul_of_nonneg_right one mn]

private theorem residual_bound {Ω : Set E} {G : E → W} {p : PhaseSpace} (a : Solver Ω G p)
    (h : History) (z : TimePhase) {r M : ℝ} (hr : 1 ≤ r) (mn : 0 ≤ M)
    (small : ‖tail a h z‖ ≤ M) (j : Fin 4) : ‖FiniteWaves.residual a h (frequency r) z j‖ ≤ (3*M)*r^2 := by
  let v := tail a h z
  have v1 : ‖v.1 j‖ ≤ M := (norm_le_pi_norm v.1 j).trans ((norm_fst_le v).trans small)
  have v2 : ‖v.2.1 j‖ ≤ M := (norm_le_pi_norm v.2.1 j).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans small))
  have v3 : ‖v.2.2 j‖ ≤ M := (norm_le_pi_norm v.2.2 j).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans small))
  simpa only [v,tail,Pi.add_apply,Complex.ofReal_add,oscillation,FiniteWaves.residual] using
    oscillatory_bound (phase a.chart z) hr mn v1 v2 v3

def Bound {Ω : Set E} {G : E → W} {p : PhaseSpace} (a : Solver Ω G p) (f : PhaseSpace → E)
    (T : ℝ) (n : ℕ) (A : ℝ) : Prop :=
  ∀ q : PhaseSpace, (∀ t ∈ uIcc 0 T, (t,q) ∈ a.domain) → ∀ r ≥ 1, ∀ j : Fin 4,
    ‖ModeField.error a f T (frequency r) n q j‖ ≤ A/r^(n+1)

theorem uniform {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)
    {f : ι → PhaseSpace → E} (jf : Estimates (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f)
    (n : ℕ) : Uniform (input (ball (0:E) R) G) (fun i A => Bound (a.object i).solver (f i) T n A) := by
  obtain ⟨h,j,k⟩ := a.histories jf n
  have two := ((a.part h 2).add (a.part j 1) a.terminal_open).add (a.part k 0) a.terminal_open
  have one := (a.part h 1).add (a.part j 0) a.terminal_open
  have all : On (input (ball (0:E) R) G) a.terminal
      (fun i => tail (a.object i).solver (history (a.object i).solver (f i) n)) :=
    two.pair (one.pair (a.part h 0) a.terminal_open) a.terminal_open
  apply transform (all.orders 0)
  intro M mn
  refine ⟨(3*M)*|T|,mul_nonneg (by positivity) (abs_nonneg _),?_⟩
  intro i jets q line r hr c
  let s := (a.object i).solver
  let H := history s (f i) n
  have small (t : ℝ) (ht : t ∈ uIcc 0 T) : ‖tail s H (t,q)‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using jets 0 le_rfl (t,q) (line t ht)
  have integral := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
    (f := fun t => FiniteWaves.residual s H (frequency r) (t,q) c) (C := (3*M)*r^2)
    (fun t ht => residual_bound s H (t,q) hr mn (small t (uIoc_subset_uIcc ht)) c)
  have rp : 0 < r := zero_lt_one.trans_le hr
  rw [sub_zero] at integral
  change ‖(∫ t in (0:ℝ)..T, FiniteWaves.residual s H (frequency r) (t,q) c)/(frequency r)^(n+3)‖ ≤ _
  rw [norm_div,norm_pow,norm_frequency rp.le]
  apply (div_le_div_of_nonneg_right integral (pow_nonneg rp.le _)).trans_eq
  rw [show n+3 = (n+1)+2 by omega,pow_add]
  field_simp
  ring

end
end Conformal49.FiniteTransportDefect
