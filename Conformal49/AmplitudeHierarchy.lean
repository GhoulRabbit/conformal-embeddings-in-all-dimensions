import Conformal49.TransportSolver
import Conformal49.AmplitudeJets

/-! The complete sequence of geometrically determined amplitudes, with no loss
of domain from one transport equation to the next. -/
namespace Conformal49.AmplitudeHierarchy
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeJets
open ReferenceRays (PhaseSpace)
open scoped Topology ContDiff
noncomputable section

abbrev History := Amplitude × Amplitude × Amplitude
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)

def source (h : History) (z : TimePhase) : E :=
  -(part G (phase a.chart) 2 h.1 z + part G (phase a.chart) 1 h.2.1 z + part G (phase a.chart) 0 h.2.2 z)

def history (initial : PhaseSpace → E) : ℕ → History
  | 0 => (a.solve initial (fun _ => 0),0,0)
  | n+1 =>
    let h := history initial n
    (a.solve (fun _ => 0) (source a h),h.1,h.2.1)

structure Regular (K : Set E) (v : Amplitude) : Prop where
  smooth : ContDiffOn ℝ ord v a.domain
  support : ∀ z ∈ a.domain, foot a.chart z ∉ K → v z = 0

def RegularHistory (K : Set E) (h : History) : Prop :=
  Regular a K h.1 ∧ Regular a K h.2.1 ∧ Regular a K h.2.2

variable (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
include op hg piv

private theorem regular_part {K : Set E} (closed : IsClosed K) (n : ℕ)
    {v : Amplitude} (hv : Regular a K v) : Regular a K (part G (phase a.chart) n v) := by
  have law := a.laws op hg piv
  refine ⟨smooth_part op hg piv a.openDomain (fun z hz => (law.2.2.2.2 z hz).1) law.1 n hv.smooth,?_⟩
  intro z hz off
  have near : ∀ᶠ w in 𝓝 z, foot a.chart w ∈ Kᶜ :=
    (law.2.1.contDiffAt (a.openDomain.mem_nhds hz)).continuousAt.tendsto (closed.isOpen_compl.mem_nhds off)
  apply zero_part
  filter_upwards [a.openDomain.mem_nhds hz,near] with w hw outside
  exact hv.support w hw outside

theorem regular_source {K : Set E} (closed : IsClosed K) {h : History} (reg : RegularHistory a K h) :
    Regular a K (source a h) := by
  have first := regular_part a op hg piv closed 2 reg.1
  have second := regular_part a op hg piv closed 1 reg.2.1
  have third := regular_part a op hg piv closed 0 reg.2.2
  exact ⟨((first.smooth.add second.smooth).add third.smooth).neg,
    fun z hz off => by simp only [source,first.support z hz off,second.support z hz off,third.support z hz off,add_zero,neg_zero]⟩

theorem regular_all {K : Set E} (closed : IsClosed K) {initial : PhaseSpace → E}
    (si : ContDiffOn ℝ ord initial a.frame.B)
    (support : ∀ p ∈ a.frame.B, p.1 ∉ K → initial p = 0) (n : ℕ) :
    RegularHistory a K (history a initial n) := by
  have zero : Regular a K (0 : Amplitude) := ⟨contDiffOn_const,fun _ _ _ => rfl⟩
  induction n with
  | zero =>
    exact ⟨⟨a.solve_smooth si contDiffOn_const,fun _ hz off => a.support K support (fun _ _ _ => rfl) hz off⟩,zero,zero⟩
  | succ n ih =>
    have sr := regular_source a op hg piv closed ih
    exact ⟨⟨a.solve_smooth contDiffOn_const sr.smooth,fun _ hz off => a.support K (fun _ _ _ => rfl) sr.support hz off⟩,ih.1,ih.2.1⟩

omit op hg piv in
theorem initial_zero (initial : PhaseSpace → E) {p : PhaseSpace} (hp : ((0:ℝ),p) ∈ a.domain) :
    (history a initial 0).1 (0,p) = initial p := a.solve_initial _ _ hp

omit op hg piv in
theorem initial_succ (initial : PhaseSpace → E) (n : ℕ) {p : PhaseSpace} (hp : ((0:ℝ),p) ∈ a.domain) :
    (history a initial (n+1)).1 (0,p) = 0 := a.solve_initial (fun _ => 0) (source a (history a initial n)) hp

theorem first_transport {initial : PhaseSpace → E} (si : ContDiffOn ℝ ord initial a.frame.B)
    {z : TimePhase} (hz : z ∈ a.domain) (i : Fin 4) :
    ScalarizedEvolution.transportSystem G (phase a.chart) (fun j q => (history a initial 0).1 q j) i z = 0 :=
  a.solves op hg piv si (rhs := fun _ => 0) contDiffOn_const hz i

theorem next_transport {initial : PhaseSpace → E} (si : ContDiffOn ℝ ord initial a.frame.B)
    (n : ℕ) {z : TimePhase} (hz : z ∈ a.domain) (i : Fin 4) :
    ScalarizedEvolution.transportSystem G (phase a.chart) (fun j q => (history a initial (n+1)).1 q j) i z =
      source a (history a initial n) z i := by
  have reg := regular_all a op hg piv isClosed_univ si (fun _ _ h => False.elim (h trivial)) n
  exact a.solves op hg piv contDiffOn_const (regular_source a op hg piv isClosed_univ reg).smooth hz i

end
end Conformal49.AmplitudeHierarchy
