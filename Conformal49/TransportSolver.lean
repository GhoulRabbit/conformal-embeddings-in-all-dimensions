import Conformal49.TransportReaction
import Conformal49.TransportCoordinates
import Conformal49.FundamentalTransport

/-! An initialized right inverse for the coupled transport system, on a domain
shared by all smooth sources, with propagation of support in initial coordinates. -/
namespace Conformal49.TransportSolver
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportReaction FundamentalTransport
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

def chartDomain {Ω : Set E} {G : E → W} {p : PhaseSpace} {a : Patch Ω G p} (c : a.Inverse) :=
  interior {q : TimePhase | q ∈ a.strip ∧ a.projection q ∈ c.U ∧ c.lift (a.projection q) = q}

def alongRay {Ω : Set E} {G : E → W} {p : PhaseSpace} {a : Patch Ω G p} (c : a.Inverse) (q : TimePhase) :=
  reaction G (phase c) (a.projection q)

structure Solver (Ω : Set E) (G : E → W) (p : PhaseSpace) where
  ray : Patch Ω G p
  chart : ray.Inverse
  frame : Frame (chartDomain chart) (alongRay chart) p

theorem exists_solver {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {p : PhaseSpace}
    (hx : p.1 ∈ Ω) : Nonempty (Solver Ω G p) := by
  obtain ⟨a⟩ := exists_patch op hg piv hx
  obtain ⟨c⟩ := a.exists_inverse
  have near : ((0:ℝ),p) ∈ chartDomain c := mem_interior_iff_mem_nhds.mpr (TransportCoordinates.local_left c)
  have prop (q : TimePhase) (hq : q ∈ chartDomain c) :
      q ∈ a.strip ∧ a.projection q ∈ c.U ∧ c.lift (a.projection q)=q :=
    interior_subset (s := {v : TimePhase | v ∈ a.strip ∧ a.projection v ∈ c.U ∧ c.lift (a.projection v)=v}) hq
  have law := generates op hg piv c
  have sr := TransportReaction.smooth op hg piv c.openU (fun z hz => (law.2.2.2.2 z hz).1) law.1
  have sc : ContDiffOn ℝ ord (alongRay c) (chartDomain c) :=
    sr.comp (a.smooth_projection.mono (fun q h => (prop q h).1)) (fun q h => (prop q h).2.1)
  obtain ⟨f⟩ := exists_frame isOpen_interior near sc
  exact ⟨⟨a,c,f⟩⟩

namespace Solver
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)

def domain := a.chart.U ∩ a.chart.lift ⁻¹' a.frame.strip

theorem openDomain : IsOpen a.domain :=
  a.chart.smooth.continuousOn.isOpen_inter_preimage a.chart.openU (isOpen_Ioo.prod a.frame.openB)

theorem center : ((0:ℝ),p₀) ∈ a.domain := by
  refine ⟨a.chart.center,?_⟩
  change a.chart.lift (0,p₀) ∈ a.frame.strip
  rw [a.chart.base_lift]
  exact ⟨⟨neg_lt_zero.mpr a.frame.positive,a.frame.positive⟩,a.frame.center⟩

theorem at_source {q : TimePhase} (hq : q ∈ a.frame.strip) :
    q ∈ a.ray.strip ∧ a.ray.projection q ∈ a.domain ∧ a.chart.lift (a.ray.projection q) = q := by
  obtain ⟨h,inside,back⟩ : q ∈ a.ray.strip ∧ a.ray.projection q ∈ a.chart.U ∧ a.chart.lift (a.ray.projection q)=q :=
    interior_subset (s := {v : TimePhase | v ∈ a.ray.strip ∧ a.ray.projection v ∈ a.chart.U ∧ a.chart.lift (a.ray.projection v)=v}) (a.frame.inside hq)
  exact ⟨h,⟨inside,show a.chart.lift (a.ray.projection q) ∈ a.frame.strip by rwa [back]⟩,back⟩

theorem laws (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) :
    Generates Ω G a.domain (phase a.chart) (foot a.chart) (momentum a.chart) :=
  PhaseEscape.generates_mono (generates op hg piv _) inter_subset_left

def solve (initial : PhaseSpace → E) (rhs : TimePhase → E) : TimePhase → E :=
  a.frame.solve initial (rhs ∘ a.ray.projection) ∘ a.chart.lift

private theorem source_smooth {rhs : TimePhase → E} (reg : ContDiffOn ℝ ord rhs a.domain) :
    ContDiffOn ℝ ord (rhs ∘ a.ray.projection) a.frame.strip :=
  reg.comp (a.ray.smooth_projection.mono (fun _ h => (a.at_source h).1)) (fun _ h => (a.at_source h).2.1)

theorem solve_smooth {initial : PhaseSpace → E} (si : ContDiffOn ℝ ord initial a.frame.B)
    {rhs : TimePhase → E} (sr : ContDiffOn ℝ ord rhs a.domain) :
    ContDiffOn ℝ ord (a.solve initial rhs) a.domain :=
  (a.frame.solve_smooth si (a.source_smooth sr)).comp
    (a.chart.smooth.mono inter_subset_left) (fun _ h => h.2)

theorem solve_initial (initial : PhaseSpace → E) (rhs : TimePhase → E) {p : PhaseSpace}
    (h : ((0:ℝ),p) ∈ a.domain) : a.solve initial rhs (0,p) = initial p := by
  have back := a.chart.initial h.1
  have data := h.2
  change a.chart.lift (0,p) ∈ a.frame.strip at data
  rw [back] at data
  change a.frame.solve initial _ (a.chart.lift (0,p)) = _
  rw [back,a.frame.solve_initial _ _ data.2]

theorem solves (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {initial : PhaseSpace → E} (si : ContDiffOn ℝ ord initial a.frame.B)
    {rhs : TimePhase → E} (sr : ContDiffOn ℝ ord rhs a.domain) {z : TimePhase} (hz : z ∈ a.domain) (i : Fin 4) :
    ScalarizedEvolution.transportSystem G (phase a.chart) (fun j q => a.solve initial rhs q j) i z = rhs z i := by
  let w := a.frame.solve initial (rhs ∘ a.ray.projection)
  let q := a.chart.lift z
  have hq : q ∈ a.frame.strip := hz.2
  have rr := a.source_smooth sr
  have sw : DifferentiableAt ℝ w q := ((a.frame.solve_smooth si rr).contDiffAt
    ((isOpen_Ioo.prod a.frame.openB).mem_nhds hq)).differentiableAt (by simp [ord])
  have ds : DifferentiableAt ℝ (a.solve initial rhs) z :=
    ((a.solve_smooth si sr).contDiffAt (a.openDomain.mem_nhds hz)).differentiableAt (by simp [ord])
  apply components ds
  change fderiv ℝ (w ∘ a.chart.lift) z _ = _
  rw [TransportCoordinates.pulls_time a.chart op hg piv hz.1 sw]
  have time := (Patch.time_direction sw).unique (a.frame.solve_time initial rr hq.1 hq.2)
  have reaches : a.ray.projection q = z := a.chart.reaches z hz.1
  change fderiv ℝ w q (1,0) = reaction G (phase a.chart) (a.ray.projection q) (w q) + rhs (a.ray.projection q) at time
  rwa [reaches] at time

/-- Vanishing of both data along rays whose initial position is outside K
implies vanishing of the solution along all those rays. -/
theorem support (K : Set E) {initial : PhaseSpace → E} (hi : ∀ p ∈ a.frame.B, p.1 ∉ K → initial p = 0)
    {rhs : TimePhase → E} (hr : ∀ z ∈ a.domain, foot a.chart z ∉ K → rhs z = 0)
    {z : TimePhase} (hz : z ∈ a.domain) (outside : foot a.chart z ∉ K) : a.solve initial rhs z = 0 := by
  let q := a.chart.lift z
  have hq : q ∈ a.frame.strip := hz.2
  have off : q.2.1 ∉ K := outside
  have zero : (0:ℝ) ∈ Ioo (-a.frame.T) a.frame.T := ⟨neg_lt_zero.mpr a.frame.positive,a.frame.positive⟩
  let f (w : TimePhase) := Ring.inverse (a.frame.F w) (rhs (a.ray.projection w))
  have van : RayPrimitive.primitive f q = 0 := by
    change (∫ s in (0:ℝ)..q.1, f (s,q.2)) = 0
    calc
      _ = ∫ _s in (0:ℝ)..q.1, (0:E) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have qt : (t,q.2) ∈ a.frame.strip := ⟨ordConnected_Ioo.uIcc_subset zero hq.1 ht,hq.2⟩
        obtain ⟨_,inside,back⟩ := a.at_source qt
        have same : foot a.chart (a.ray.projection (t,q.2)) = q.2.1 := by
          unfold foot
          rw [back]
        simp only [f,hr _ inside (same ▸ off),map_zero]
      _ = 0 := by simp
  change a.frame.F q (initial q.2 + RayPrimitive.primitive f q) = 0
  rw [van,hi q.2 hq.2 off,add_zero,map_zero]

end Solver
end
end Conformal49.TransportSolver
