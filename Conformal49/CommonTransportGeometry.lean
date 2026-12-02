import Conformal49.UniformHamiltonChart
import Conformal49.TransportFrameJets
import Conformal49.TransportSolver

/-! A transport fundamental matrix covers the full prescribed physical
tube for the Hamilton chart. Both the incoming and the terminal tubes are
chosen before the moving background or the transport coefficient. -/
namespace Conformal49.CommonTransportGeometry
open Set Filter Metric Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi UniformHamiltonChart FundamentalTransport TransportSolver
open ReferenceRays (PhaseSpace)
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

def initial (d : ℝ) : Set PhaseSpace := ball 0 d ×ˢ ball 0 (5/4)
def tube (T d : ℝ) : Set TimePhase := Ioo (-T) T ×ˢ (ball 0 (3*d/4) ×ˢ ball 0 (5/4))

private theorem source_inside {Ω : Set E} {G : E → W} {K M T d : ℝ}
    {f : PhaseSpace → PhaseSpace} (a : UniformFlow.Family f K) (c : UniformFoot.Inverse a)
    (hd : 0 < d) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d/4)
    {r : Patch Ω G ((0:E),(0:E))} (u : r.Inverse) (wt : r.T = T) (wb : r.B = initialSet d)
    (flow : r.ray = a.flow) (lift_eq : u.lift = lift c.foot) (eqU : u.U = cylinder T d) :
    Ioo (-T) T ×ˢ initial d ⊆ chartDomain u := by
  apply interior_maximal _ (isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball))
  intro q hq
  have tim := clock q.1 hq.1
  have fb := a.displacement M hM speed q (tim.1.trans (by norm_num))
  have dist := (norm_fst_le (a.flow q-q.2)).trans_lt (fb.trans_lt tim.2)
  change ‖(a.flow q).1-q.2.1‖ < d/4 at dist
  have x := mem_ball_zero_iff.mp hq.2.1
  have moved := norm_sub_norm_le (a.flow q).1 q.2.1
  have src : q ∈ r.strip := by
    change q ∈ Ioo (-r.T) r.T ×ˢ r.B
    rw [wt,wb]
    exact ⟨hq.1,ball_subset_ball (by linarith : d ≤ 4*d) hq.2.1,
      ball_subset_ball (by norm_num : (5/4:ℝ) ≤ 3/2) hq.2.2⟩
  have posEq : (r.projection q).2.1 = (a.flow q).1 := by
    change (r.ray q).1 = _; rw [flow]
  have trg : r.projection q ∈ u.U := by
    rw [eqU]
    refine ⟨hq.1,mem_ball_zero_iff.mpr ?_,hq.2.2⟩
    rw [posEq]; linarith
  have hit : (a.flow ((r.projection q).1,(q.2.1,(r.projection q).2.2))).1 = (r.projection q).2.1 :=
    posEq.symm
  have pre := c.unique (r.projection q) tim.1 q.2.1 hit
  refine ⟨src,trg,?_⟩
  rw [lift_eq]
  exact Prod.ext rfl (Prod.ext pre.symm rfl)

private theorem lift_inside {Ω : Set E} {G : E → W} {K M T d : ℝ}
    {f : PhaseSpace → PhaseSpace} (a : UniformFlow.Family f K) (c : UniformFoot.Inverse a)
    (hd : 0 < d) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d/4)
    {r : Patch Ω G ((0:E),(0:E))} (u : r.Inverse) (lift_eq : u.lift = lift c.foot)
    (eqU : u.U = cylinder T d) {z : TimePhase} (hz : z ∈ tube T d) :
    z ∈ u.U ∧ u.lift z ∈ Ioo (-T) T ×ˢ initial d := by
  have tm := clock z.1 hz.1
  have diff := (c.displacement M hM speed tm.1).trans_lt tm.2
  have no := norm_sub_norm_le (c.foot z) z.2.1
  rw [norm_sub_rev] at no
  have hx := mem_ball_zero_iff.mp hz.2.1
  rw [eqU,lift_eq]
  exact ⟨⟨hz.1,ball_subset_ball (by linarith : 3*d/4 ≤ 2*d) hz.2.1,hz.2.2⟩,
    hz.1,mem_ball_zero_iff.mpr (by change ‖c.foot z‖ < d; linarith),hz.2.2⟩

theorem frame_for_chart_controlled {Ω : Set E} {G : E → W} {K M T d : ℝ}
    (op : IsOpen Ω) (sg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {f : PhaseSpace → PhaseSpace} (a : UniformFlow.Family f K) (c : UniformFoot.Inverse a)
    (hT : 0 < T) (hd : 0 < d) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d/4)
    {r : Patch Ω G ((0:E),(0:E))} (u : r.Inverse) (wt : r.T = T) (wb : r.B = initialSet d)
    (flow : r.ray = a.flow) (lift_eq : u.lift = lift c.foot) (eqU : u.U = cylinder T d) :
    ∃ fr : Frame (chartDomain u) (alongRay u) ((0:E),(0:E)),
      fr.T = T ∧ fr.B = initial d ∧ tube T d ⊆ (Solver.mk r u fr).domain ∧
        TransportFrameJets.Controlled T (initial d) (alongRay u) fr.F := by
  let D := Ioo (-T) T ×ˢ initial d
  have prop (q : TimePhase) (hq : q ∈ chartDomain u) :
      q ∈ r.strip ∧ r.projection q ∈ u.U ∧ u.lift (r.projection q) = q :=
    interior_subset (s := {v : TimePhase | v ∈ r.strip ∧ r.projection v ∈ u.U ∧ u.lift (r.projection v) = v}) hq
  have sub : D ⊆ chartDomain u := source_inside a c hd hM speed clock u wt wb flow lift_eq eqU
  have law := generates op sg piv u
  have sr := TransportReaction.smooth op sg piv u.openU (fun z hz => (law.2.2.2.2 z hz).1) law.1
  have s : ContDiffOn ℝ ord (alongRay u) D := sr.comp
    (r.smooth_projection.mono (fun q h => (prop q (sub h)).1)) (fun q h => (prop q (sub h)).2.1)
  have ctr : ((0:E),(0:E)) ∈ initial d := ⟨mem_ball_self hd,mem_ball_self (by norm_num)⟩
  obtain ⟨fr,ft,base,est⟩ := TransportFrameJets.realize hT (isOpen_ball.prod isOpen_ball) ctr sub s
  refine ⟨fr,ft,base,?_,est⟩
  intro z hz
  obtain ⟨trg,inSource⟩ := lift_inside a c hd hM speed clock u lift_eq eqU hz
  refine ⟨trg,?_⟩
  change u.lift z ∈ Ioo (-fr.T) fr.T ×ˢ fr.B
  rwa [ft,base]

theorem frame_for_chart {Ω : Set E} {G : E → W} {K M T d : ℝ}
    (op : IsOpen Ω) (sg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {f : PhaseSpace → PhaseSpace} (a : UniformFlow.Family f K) (c : UniformFoot.Inverse a)
    (hT : 0 < T) (hd : 0 < d) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d/4)
    {r : Patch Ω G ((0:E),(0:E))} (u : r.Inverse) (wt : r.T = T) (wb : r.B = initialSet d)
    (flow : r.ray = a.flow) (lift_eq : u.lift = lift c.foot) (eqU : u.U = cylinder T d) :
    ∃ fr : Frame (chartDomain u) (alongRay u) ((0:E),(0:E)),
      fr.T = T ∧ fr.B = initial d ∧ tube T d ⊆ (Solver.mk r u fr).domain := by
  obtain ⟨fr,ft,fb,tube,_⟩ := frame_for_chart_controlled op sg piv a c hT hd hM speed clock u wt wb flow lift_eq eqU
  exact ⟨fr,ft,fb,tube⟩

end
end Conformal49.CommonTransportGeometry
