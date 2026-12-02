import Conformal49.AmplitudeHierarchy
import Conformal49.WaveLinearity

/-! All finite transport expansions, with an explicit three-term remainder and
initial data, on one and the same open geometric chart. -/
namespace Conformal49.FiniteWaves
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeJets AmplitudeHierarchy OscillatoryExpansion
open ReferenceRays (PhaseSpace)
open scoped Topology ContDiff
noncomputable section
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)

def plane (v : Amplitude) (l : ℂ) (i : Fin 4) := packet l (phase a.chart) (fun q => v q i)

def wave (data : PhaseSpace → E) (l : ℂ) : ℕ → Fin 4 → TimePhase → ℂ
  | 0 => plane a (history a data 0).1 l
  | n+1 => fun i z => l * wave data l n i z + plane a (history a data (n+1)).1 l i z

def residual (h : History) (l : ℂ) (z : TimePhase) (i : Fin 4) : ℂ :=
  let P (m : ℕ) (v : Amplitude) := (part G (phase a.chart) m v z i : ℂ)
  Complex.exp (l * (phase a.chart z : ℂ)) *
    (l^2 * (P 2 h.1 + P 1 h.2.1 + P 0 h.2.2) + l * (P 1 h.1 + P 0 h.2.1) + P 0 h.1)

variable (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
include op hg piv

theorem smooth_wave {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B) (l : ℂ)
    (n : ℕ) (i : Fin 4) : ContDiffOn ℝ ord (wave a data l n i) a.domain := by
  have reg (m : ℕ) := (regular_all a op hg piv isClosed_univ si
    (fun _ _ off => False.elim (off trivial)) m).1.smooth
  have each (m : ℕ) : ContDiffOn ℝ ord (plane a (history a data m).1 l i) a.domain :=
    WaveLinearity.packet_smooth (a.laws op hg piv).1 (contDiffOn_pi.mp (reg m) i) l
  induction n with
  | zero => exact each 0
  | succ n ih => exact (contDiffOn_const.mul ih).add (each _)

private theorem single {v : Amplitude} (sv : ContDiffOn ℝ ord v a.domain)
    (l : ℂ) {z : TimePhase} (hz : z ∈ a.domain) (i : Fin 4) :
    WaveLinearity.evolution G l (plane a v l) z i =
      let P (m : ℕ) := (part G (phase a.chart) m v z i : ℂ)
      Complex.exp (l * (phase a.chart z : ℂ)) * (P 0 + l*P 1 + l^2*P 2 +
        l^3 * (ScalarizedEvolution.transportSystem G (phase a.chart) (fun j q => v q j) i z : ℂ)) := by
  let law := a.laws op hg piv
  have e := ScalarizedEvolution.evolution op hg piv a.openDomain law
    (fun j q => v q j) (contDiffOn_pi.mp sv) hz i l
  change WaveLinearity.evolution G l (plane a v l) z i = _ at e
  rw [e]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,one_mul,packet,part]
  ring

omit op hg piv in
private theorem zero_coeff (n : ℕ) (z : TimePhase) (i : Fin 4) : part G (phase a.chart) n 0 z i = 0 :=
  congrFun (zero_part G (phase a.chart) n (z := z) (v := 0) Filter.EventuallyEq.rfl) i

/-- The source-side remainder always has degree at most two, although
the initial datum is multiplied by the arbitrarily large power l^n. -/
theorem residual_identity {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B)
    (l : ℂ) (n : ℕ) {z : TimePhase} (hz : z ∈ a.domain) (i : Fin 4) :
    WaveLinearity.evolution G l (wave a data l n) z i = residual a (history a data n) l z i := by
  have reg (m : ℕ) := (regular_all a op hg piv isClosed_univ si
    (fun _ _ off => False.elim (off trivial)) m).1.smooth
  have law := a.laws op hg piv
  induction n with
  | zero =>
    change WaveLinearity.evolution G l (plane a (history a data 0).1 l) z i = _
    rw [single a op hg piv (reg 0) l hz i,first_transport a op hg piv si hz i]
    simp only [residual,show (history a data 0).2.1 = 0 from rfl,show (history a data 0).2.2 = 0 from rfl,
      zero_coeff,Complex.ofReal_zero]
    ring
  | succ n ih =>
    have next (j : Fin 4) : ContDiffOn ℝ ord (plane a (history a data (n+1)).1 l j) a.domain :=
      WaveLinearity.packet_smooth law.1 (contDiffOn_pi.mp (reg _) j) l
    change WaveLinearity.evolution G l (fun j q => l * wave a data l n j q + plane a (history a data (n+1)).1 l j q) z i = _
    rw [WaveLinearity.linear op hg piv a.openDomain (fun q hq => (law.2.2.2.2 q hq).1)
      (smooth_wave a op hg piv si l n) next l l hz i,ih,single a op hg piv (reg _) l hz i,
      next_transport a op hg piv si n hz i]
    simp only [source,residual,Pi.neg_apply,Pi.add_apply,Complex.ofReal_neg,Complex.ofReal_add,
      show (history a data (n+1)).2.1 = (history a data n).1 from rfl,
      show (history a data (n+1)).2.2 = (history a data n).2.1 from rfl]
    ring

omit op hg piv in
theorem initial (data : PhaseSpace → E) (l : ℂ) (n : ℕ) {p : PhaseSpace} (hp : ((0:ℝ),p) ∈ a.domain) (i : Fin 4) :
    wave a data l n i (0,p) = l^n * Complex.exp (l * (phase a.chart (0,p) : ℂ)) * (data p i : ℂ) := by
  induction n with
  | zero => simp [wave,plane,packet,initial_zero a data hp]
  | succ n ih => simp only [wave,plane,packet,initial_succ a data n hp,Pi.zero_apply,Complex.ofReal_zero,
      mul_zero,add_zero,ih,pow_succ]; ring

theorem outside {K : Set E} (closed : IsClosed K) {data : PhaseSpace → E}
    (si : ContDiffOn ℝ ord data a.frame.B) (support : ∀ p ∈ a.frame.B, p.1 ∉ K → data p = 0)
    (l : ℂ) (n : ℕ) {z : TimePhase} (hz : z ∈ a.domain) (off : foot a.chart z ∉ K) (i : Fin 4) :
    wave a data l n i z = 0 := by
  have zero (m : ℕ) := (regular_all a op hg piv closed si support m).1.support z hz off
  induction n with
  | zero => simp [wave,plane,packet,zero 0]
  | succ n ih => simp [wave,plane,packet,ih,zero (n+1)]

end
end Conformal49.FiniteWaves
