import Conformal49.UniformHamiltonChart
import Conformal49.FieldJetBounds
import Conformal49.CommonTransportGeometry
import Conformal49.RayInputBounds

/-! One time interval and one physical ball for the genuine Hamilton--Jacobi
phase of every background in a finite-jet neighborhood of the analytic
reference. All unit directions and a closed frequency band around them
are included; late-time rays have their feet outside the inner ball. -/
namespace Conformal49.UniformReferencePhase
open Set Filter Metric Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceNeighborhood (jet)
open ReferenceFlow (thirdJet)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open FieldJetBounds (fourthData)
open HamiltonFamily HamiltonJacobi UniformHamiltonChart
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def band : Set E := closedBall 0 (9/8) \ ball 0 (7/8)

theorem sphere_in_band : sphere (0:E) 1 ⊆ band := by
  intro η hη
  have n : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  exact ⟨mem_closedBall_zero_iff.mpr (by rw [n]; norm_num),fun h => by
    have low := mem_ball_zero_iff.mp h
    linarith⟩

private theorem nonempty_band : band.Nonempty := by
  let e : E := fun _ => 1
  have n : ‖e‖ = 1 := by simp [e,pi_norm_const]
  exact ⟨e,sphere_in_band (mem_sphere_zero_iff_norm.mpr n)⟩

private theorem band_pos : (0:E) ∉ band :=
  fun h => h.2 (mem_ball_self (by norm_num))

private theorem choose_time {K M d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∃ T > 0, ∀ t ∈ Ioo (-(4*T)) (4*T), |t| * K < 1/4 ∧ |t| * M < d ∧ |t| * (K*M) < c/2 := by
  have near (A b : ℝ) (hb : 0 < b) : ∀ᶠ t : ℝ in 𝓝 0, |t| * A < b :=
    (continuous_abs.mul continuous_const).continuousAt.tendsto (Iio_mem_nhds (by simpa using hb))
  obtain ⟨u,hu,small⟩ := Metric.mem_nhds_iff.mp ((near K (1/4) (by norm_num)).and
    ((near M d hd).and (near (K*M) (c/2) (half_pos hc))))
  refine ⟨u/4,by positivity,fun t ht => ?_⟩
  apply small
  rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

private theorem project_distance (G A : E → W) (x : E) :
    dist (jet G x) (jet A x) ≤ dist (fourthData G x) (fourthData A x) := by
  have fst {S T : Type} [PseudoMetricSpace S] [PseudoMetricSpace T] (s t : S × T) :
      dist s.1 t.1 ≤ dist s t := le_max_left _ _
  have h3 := fst (thirdJet G x) (thirdJet A x)
  have h4 := fst (fourthData G x) (fourthData A x)
  rw [ReferenceFlow.thirdJet_first,ReferenceFlow.thirdJet_first] at h3
  rw [FieldJetBounds.fourth_first,FieldJetBounds.fourth_first] at h4
  exact h3.trans h4

private theorem pivot_of_regular (G : E → W) (x : E) (h : FieldJetBounds.regular (jet G x)) :
    (pivot G x).det ≠ 0 := by
  unfold FieldJetBounds.regular at h
  rwa [ReferenceNeighborhood.pivotMatrix_jet] at h

/-- All constants, including the phase domain and escape radius, are chosen
before the moving background. The hypothesis compares derivatives only
through order four with the constructed reference. -/
structure TransportData (G : E → W) (R T d b : ℝ) where
  solver : TransportSolver.Solver (ball 0 R) G ((0:E),(0:E))
  pivot_ne : ∀ x ∈ ball 0 R, (pivot G x).det ≠ 0
  regular : ∀ η ∈ band, gradient (principalCoefficient G 0,η) ≠ 0
  chart_eq : solver.chart.U = cylinder (4*T) d
  time_eq : solver.frame.T = 4*T
  source_eq : solver.frame.B = CommonTransportGeometry.initial d
  tube_sub : CommonTransportGeometry.tube (4*T) d ⊆ solver.domain
  frame_jets : TransportFrameJets.Controlled (4*T) (CommonTransportGeometry.initial d)
    (TransportSolver.alongRay solver.chart) solver.frame.F
  generates : Generates (ball 0 R) G (cylinder (4*T) d)
    (phase solver.chart) (foot solver.chart) (momentum solver.chart)
  late : ∀ t ∈ Icc T (2*T), ∀ x ∈ closedBall (0:E) (2*b), ∀ η ∈ band,
    (t,(x,η)) ∈ solver.domain ∧ foot solver.chart (t,(x,η)) ∉ closedBall (0:E) (2*b)

theorem guarded_chart_data {O F a} (ref : Reference O F a) :
    ∃ R ε T d b : ℝ, 0 < R ∧ 0 < ε ∧ 0 < T ∧ 0 < d ∧ 0 < b ∧ b ≤ d/4 ∧
      closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      4*d ≤ R ∧ ∃ (S : Set ReferenceFlow.ThirdJet) (H : ℕ → ℕ → ℝ → ℝ), IsCompact S ∧
        (∀ j ∈ S, FieldJetBounds.regular j.1) ∧ (∀ l n M, 0 ≤ H l n M) ∧ ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∃ data : TransportData G R T d b, (∀ x ∈ ball (0:E) R, thirdJet G x ∈ S) ∧
          data.solver.ray.T = 4*T ∧ data.solver.ray.B = UniformHamiltonChart.initialSet d ∧
          RayInputBounds.Guarded R (4*T) d G
          data.solver.ray.ray (foot data.solver.chart) H := by
  obtain ⟨R,ε₁,M,hR,he₁,hM,dom,S,cs,regularSet,upper⟩ := FieldJetBounds.compact_closure_at_reference ref 4
  have compact : IsCompact band := (isCompact_closedBall (0:E) (9/8)).diff isOpen_ball
  obtain ⟨r,ε₂,c,hr,he₂,hc,_,lower⟩ :=
    ReferenceNeighborhood.fixed_ball_of_reference ref compact nonempty_band band_pos
  obtain ⟨K,hK,weights,nonnegative,cut⟩ := UniformCutoff.extend_controlled (E := E) hR hM.le
  let d := min (min (R/16) (r/16)) (1/8)
  have hd : 0 < d := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have dR : d ≤ R/16 := (min_le_left ..).trans (min_le_left ..)
  have dr : d ≤ r/16 := (min_le_left ..).trans (min_le_right ..)
  have d1 : d ≤ 1/8 := min_le_right .. 
  obtain ⟨T,hT,clock⟩ := choose_time (K := K) (M := M) (by positivity : 0 < d/4) hc
  let b := min (d/4) (T*c/16)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have bd : b ≤ d/4 := min_le_left .. 
  have bc : b ≤ T*c/16 := min_le_right .. 
  obtain ⟨H,nnH,high⟩ := RayInputBounds.choose_guarded S cs regularSet weights nonnegative (4*T) d
  refine ⟨R,min ε₁ ε₂,T,d,b,hR,lt_min he₁ he₂,hT,hd,hb,bd,dom,by linarith,S,H,cs,regularSet,nnH,?_⟩
  intro G sg close
  obtain ⟨inside,bounds⟩ := upper G sg (fun x hx => (close x hx).trans_le (min_le_left ..))
  have piv (x : E) (hx : x ∈ ball 0 R) : (pivot G x).det ≠ 0 :=
    pivot_of_regular G x (bounds (x,0) hx (mem_closedBall_self (by norm_num))).1
  let v := field (energy G)
  have sm : ContDiffOn ℝ ord v (UniformCutoff.outer R) := by
    intro p hp
    have hH : ContDiffOn ℝ ord (energy G) (ball (0:E) R ×ˢ univ) :=
      moving_determinant_smooth isOpen_ball sg piv
    have src : p ∈ ball (0:E) R ×ˢ (univ : Set E) := ⟨hp.1,mem_univ _⟩
    have df := (hH.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds src)).fderiv_right (m := ord) (by simp [ord])
    exact (ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => df.clm_apply (g := fun _ => ((0:E),unitVector i)) contDiffAt_const)
      (contDiffAt_pi.mpr fun i => (df.clm_apply (g := fun _ => (unitVector i,(0:E))) contDiffAt_const).neg)).contDiffWithinAt
  obtain ⟨f,sf,agree,speed,lip,higher⟩ := cut v sm (fun p hp => (bounds p hp.1 (ball_subset_closedBall hp.2)).2)
  obtain ⟨family⟩ := UniformFlow.exists_family sf hK lip
  obtain ⟨inv⟩ := UniformFoot.exists_inverse family
  have phaseClock (t : ℝ) (ht : t ∈ Ioo (-(4*T)) (4*T)) := clock t ht
  have time_pos : 0 < 4*T := by positivity
  obtain ⟨a₀,c₀,wt,wb,fl,li,eqU,ft,gen⟩ := chart_data family inv hR time_pos hd dR d1 hM.le speed sg piv
    agree (fun t ht => ⟨(phaseClock t ht).1,((phaseClock t ht).2.1).trans (by linarith)⟩)
  obtain ⟨fr,frT,frB,tube,fj⟩ := CommonTransportGeometry.frame_for_chart_controlled isOpen_ball sg piv family inv
    time_pos hd hM.le speed (fun t ht => ⟨(phaseClock t ht).1,(phaseClock t ht).2.1⟩)
    c₀ wt wb fl li eqU
  have reg (η : E) (hη : η ∈ band) : gradient (principalCoefficient G 0,η) ≠ 0 := by
    have close0 := (project_distance G (inChart F) 0).trans_lt
      ((close 0 (mem_ball_self hR)).trans_le (min_le_right ..))
    exact norm_pos_iff.mp (hc.trans ((lower G 0 (mem_ball_self hr) close0).2 η hη))
  have rays := high R G sg inside f sf higher K hK lip (fun t ht => (phaseClock t ht).1) family inv
  refine ⟨⟨⟨a₀,c₀,fr⟩,piv,reg,eqU,frT,frB,tube,fj,ft ▸ gen,?_⟩,inside,wt,wb,?_⟩
  swap
  · change RayInputBounds.Guarded R (4*T) d G a₀.ray (foot c₀) H
    rwa [fl,ft]
  intro t ht x hx η hη
  have ht0 : 0 < t := hT.trans_le ht.1
  have tim : t ∈ Ioo (-(4*T)) (4*T) := ⟨by linarith,by linarith [ht.2]⟩
  have win := phaseClock t tim
  let z : TimePhase := (t,(x,η))
  have hin : z ∈ UniformFoot.domain K := win.1
  have hnη := mem_closedBall_zero_iff.mp hη.1
  have hnx := mem_closedBall_zero_iff.mp hx
  have term : z ∈ CommonTransportGeometry.tube (4*T) d :=
    ⟨tim,mem_ball_zero_iff.mpr (by change ‖x‖ < 3*d/4; linarith),
      mem_ball_zero_iff.mpr (by change ‖η‖ < 5/4; linarith)⟩
  have shift := (inv.displacement M hM.le speed hin).trans_lt win.2.1
  have diff := norm_sub_norm_le (inv.foot z) x
  rw [norm_sub_rev] at diff
  change ‖x-inv.foot z‖ < d/4 at shift
  have fy : ‖inv.foot z‖ < 2*d := by linarith
  have p₁ : inv.foot z ∈ ball (0:E) R := mem_ball_zero_iff.mpr (by linarith)
  have p₂ : inv.foot z ∈ ball (0:E) r := mem_ball_zero_iff.mpr (by linarith)
  have ac : (inv.foot z,η) ∈ UniformCutoff.inner R :=
    ⟨mem_closedBall_zero_iff.mpr (by linarith),mem_closedBall_zero_iff.mpr (by linarith)⟩
  have close2 := (project_distance G (inChart F) (inv.foot z)).trans_lt ((close _ p₁).trans_le (min_le_right ..))
  have moves := ((lower G (inv.foot z) p₂ close2).2 η hη).le
  have drive : c ≤ ‖(f (inv.foot z,z.2.2)).1‖ := by
    rw [agree ac]
    change c ≤ ‖(field (energy G) (inv.foot z,η)).1‖
    rwa [PhaseCoordinates.position_speed isOpen_ball sg piv p₁]
  have travel : 2*(2*b) < |z.1| * c - (|z.1| * K) * (|z.1| * M) := by
    change 2*(2*b) < |t| * c - (|t| * K) * (|t| * M)
    have quick := win.2.2
    rw [abs_of_pos ht0] at quick ⊢
    have e := mul_lt_mul_of_pos_left quick ht0
    have lowerTime := mul_le_mul_of_nonneg_right ht.1 hc.le
    nlinarith only [e,bc,lowerTime,mul_pos hT hc]
  refine ⟨tube term,?_⟩
  change foot c₀ (t,(x,η)) ∉ closedBall (0:E) (2*b)
  rw [ft]
  exact inv.escape M hM.le speed hin drive travel hx

theorem bounded_chart_data {O F a} (ref : Reference O F a) :
    ∃ R ε T d b : ℝ, 0 < R ∧ 0 < ε ∧ 0 < T ∧ 0 < d ∧ 0 < b ∧ b ≤ d/4 ∧
      closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      4*d ≤ R ∧ ∃ (S : Set ReferenceFlow.ThirdJet) (H : ℕ → ℝ → ℝ), IsCompact S ∧
        (∀ j ∈ S, FieldJetBounds.regular j.1) ∧ (∀ n M, 0 ≤ H n M) ∧ ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∃ data : TransportData G R T d b, (∀ x ∈ ball (0:E) R, thirdJet G x ∈ S) ∧
          data.solver.ray.T = 4*T ∧ data.solver.ray.B = UniformHamiltonChart.initialSet d ∧
          RayInputBounds.Controls R (4*T) d G
          data.solver.ray.ray (foot data.solver.chart) H := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,dom,room,S,H,cs,reg,nn,every⟩ := guarded_chart_data ref
  refine ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,dom,room,S,H 0,cs,reg,nn 0,?_⟩
  intro G sg near
  obtain ⟨data,inside,clock,base,control⟩ := every G sg near
  exact ⟨data,inside,clock,base,control.plain⟩

theorem bounded_rays_at_reference {O F a} (ref : Reference O F a) :
    ∃ R ε T d b : ℝ, 0 < R ∧ 0 < ε ∧ 0 < T ∧ 0 < d ∧ 0 < b ∧ b ≤ d/4 ∧
      ball (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∃ H : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ H n M) ∧ ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∃ data : TransportData G R T d b, RayInputBounds.Controls R (4*T) d G
          data.solver.ray.ray (foot data.solver.chart) H := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,sub,_,_,H,_,_,nnH,all⟩ := bounded_chart_data ref
  refine ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,ball_subset_closedBall.trans sub,H,nnH,?_⟩
  intro G sg close
  obtain ⟨data,_,_,_,rays⟩ := all G sg close
  exact ⟨data,rays⟩

theorem transport_at_reference {O F a} (ref : Reference O F a) :
    ∃ R ε T d b : ℝ, 0 < R ∧ 0 < ε ∧ 0 < T ∧ 0 < d ∧ 0 < b ∧ b ≤ d/4 ∧
      ball (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        Nonempty (TransportData G R T d b) := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,sub,_,_,all⟩ := bounded_rays_at_reference ref
  refine ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,sub,?_⟩
  intro G sg close
  obtain ⟨data,_⟩ := all G sg close
  exact ⟨data⟩

theorem at_reference {O F a} (ref : Reference O F a) :
    ∃ R ε T d b : ℝ, 0 < R ∧ 0 < ε ∧ 0 < T ∧ 0 < d ∧ 0 < b ∧ b ≤ d/4 ∧
      ball (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∃ (a₀ : Patch (ball 0 R) G ((0:E),(0:E))) (c₀ : a₀.Inverse),
          c₀.U = cylinder (4*T) d ∧
          Generates (ball 0 R) G (cylinder (4*T) d) (phase c₀) (foot c₀) (momentum c₀) ∧
          ∀ t ∈ Icc T (2*T), ∀ x ∈ closedBall (0:E) (2*b), ∀ η ∈ band,
            (t,(x,η)) ∈ c₀.U ∧ foot c₀ (t,(x,η)) ∉ closedBall (0:E) (2*b) := by
  obtain ⟨R,ε,T,d,b,hR,hε,hT,hd,hb,bd,dom,common⟩ := transport_at_reference ref
  refine ⟨R,ε,T,d,b,hR,hε,hT,hd,hb,bd,dom,?_⟩
  intro G sg close
  obtain ⟨data⟩ := common G sg close
  exact ⟨data.solver.ray,data.solver.chart,data.chart_eq,data.generates,
    fun t ht x hx η hη => ⟨(data.late t ht x hx η hη).1.1,(data.late t ht x hx η hη).2⟩⟩

end
end Conformal49.UniformReferencePhase
