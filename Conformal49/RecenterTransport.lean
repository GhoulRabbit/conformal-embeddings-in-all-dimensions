import Conformal49.FieldOrder

/-! Changing the marked initial position of a common ray chart preserves
its full domain and foot map, including the same transport frame. -/
namespace Conformal49.RecenterTransport
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi FundamentalTransport TransportSolver
open ReferenceRays (PhaseSpace)
noncomputable section

theorem with_packets {Ω : Set E} {G : E → W} {p₀ p : PhaseSpace} (a : Solver Ω G p₀)
    (h : ((0:ℝ),p) ∈ a.domain) :
    ∃ s : Solver Ω G p, s.domain = a.domain ∧ foot s.chart = foot a.chart ∧ ModeField.error s = ModeField.error a ∧
      FieldOrder.profile s = FieldOrder.profile a := by
  have eqn := a.chart.initial h.1
  have src := a.chart.inside (0,p) h.1
  rw [eqn] at src
  let r : Patch Ω G p := ⟨a.ray.B,a.ray.T,a.ray.ray,a.ray.openB,src.2,a.ray.positive,
    a.ray.smooth,a.ray.initial,a.ray.evolves⟩
  let u : r.Inverse := ⟨a.chart.U,a.chart.lift,a.chart.openU,h.1,eqn,a.chart.smooth,a.chart.inside,a.chart.reaches⟩
  have fs : a.chart.lift (0,p) ∈ a.frame.strip := h.2
  rw [eqn] at fs
  let fr : Frame (chartDomain u) (alongRay u) p := ⟨a.frame.B,a.frame.T,a.frame.F,
    a.frame.positive,a.frame.openB,fs.2,a.frame.inside,a.frame.smooth,a.frame.invertible,a.frame.initial,a.frame.time⟩
  let s : Solver Ω G p := ⟨r,u,fr⟩
  have ph : phase s.chart = phase a.chart := rfl
  have so : s.solve = a.solve := rfl
  have srcEq : AmplitudeHierarchy.source s = AmplitudeHierarchy.source a := rfl
  have hist (data : PhaseSpace → E) (n : ℕ) : AmplitudeHierarchy.history s data n = AmplitudeHierarchy.history a data n := by
    induction n with
    | zero => simp only [AmplitudeHierarchy.history,so]
    | succ n ih => simp only [AmplitudeHierarchy.history,ih,so,srcEq]
  have plane (v : AmplitudeJets.Amplitude) : FiniteWaves.plane s v = FiniteWaves.plane a v := rfl
  have wave (data : PhaseSpace → E) (l : ℂ) (n : ℕ) : FiniteWaves.wave s data l n = FiniteWaves.wave a data l n := by
    induction n with
    | zero => simp only [FiniteWaves.wave,hist,plane]
    | succ n ih => simp only [FiniteWaves.wave,ih,hist,plane]
  refine ⟨s,rfl,rfl,?_,?_⟩
  · funext data t l n q j
    simp only [ModeField.error,hist,FiniteWaves.residual,ph]
  · funext data t n j r p
    simp only [FieldOrder.profile,wave]

theorem with_error {Ω : Set E} {G : E → W} {p₀ p : PhaseSpace} (a : Solver Ω G p₀)
    (h : ((0:ℝ),p) ∈ a.domain) :
    ∃ s : Solver Ω G p, s.domain = a.domain ∧ foot s.chart = foot a.chart ∧ ModeField.error s = ModeField.error a := by
  obtain ⟨s,dom,ft,err,_⟩ := with_packets a h
  exact ⟨s,dom,ft,err⟩

theorem at_point {Ω : Set E} {G : E → W} {p₀ p : PhaseSpace} (a : Solver Ω G p₀)
    (h : ((0:ℝ),p) ∈ a.domain) :
    ∃ s : Solver Ω G p, s.domain = a.domain ∧ foot s.chart = foot a.chart := by
  obtain ⟨s,dom,footEq,_⟩ := with_error a h
  exact ⟨s,dom,footEq⟩

end
end Conformal49.RecenterTransport
