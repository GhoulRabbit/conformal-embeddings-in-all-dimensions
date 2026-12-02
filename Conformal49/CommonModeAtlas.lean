import Conformal49.UniformReferencePhase
import Conformal49.RecenterTransport
import Conformal49.RegularizedModes

/-! A fixed physical ball and fixed time for the regularized parametrix
of every background near the reference. Only the coefficient functions and
the frequency truncation need to change with the background. -/
namespace Conformal49.CommonModeAtlas
open Set Filter Metric Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver PhaseEscape PhaseCover PreparedWindows ModeAtlas
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open FieldJetBounds (fourthData)
open UniformReferencePhase (band TransportData sphere_in_band)
open ReferenceRays (PhaseSpace)
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

private theorem angles_in_band {η : E} (unit : η ∈ sphere (0:E) 1) :
    closedBall η (1/16) ⊆ band := by
  intro ζ hζ
  have n := mem_sphere_zero_iff_norm.mp unit
  have dist := mem_closedBall.mp hζ
  rw [dist_eq_norm] at dist
  have hi := norm_sub_norm_le ζ η
  have lo := norm_sub_norm_le η ζ
  rw [norm_sub_rev] at lo
  exact ⟨mem_closedBall_zero_iff.mpr (by linarith),fun h => by
    have tmp := mem_ball_zero_iff.mp h; linarith⟩

theorem atlas_with_packets {G : E → W} {R T d b k : ℝ} (a : TransportData G R T d b)
    (hg : ContDiffOn ℝ ord G (ball 0 R)) (hT : 0 < T) (hd : 0 < d) (bd : b ≤ d/4)
    (hk : 0 < k) (kb : k < b) (χ : E → ℝ) (sχ : ContDiff ℝ ord χ)
    (one : ∀ x ∈ ball (0:E) k, χ x = 1) (off : ∀ x ∉ closedBall (0:E) (2*b), χ x = 0) :
    ∃ u : Atlas (ball 0 R) G 0 (sphere 0 1), u.T = T ∧ u.r = b ∧ u.inner = k ∧ u.cutoff = χ ∧
      (∀ j ∈ u.family, ModeField.error j.solver = ModeField.error a.solver) ∧
      (∀ j ∈ u.family, FieldOrder.profile j.solver = FieldOrder.profile a.solver) := by
  classical
  let Ω := ball (0:E) R
  let I := {j : Prepared Ω G 0 // j.solver.domain = a.solver.domain ∧
    foot j.solver.chart = foot a.solver.chart ∧ closedBall j.sector.center j.sector.width ⊆ band ∧
    ModeField.error j.solver = ModeField.error a.solver ∧ FieldOrder.profile j.solver = FieldOrder.profile a.solver}
  let V (i : I) := ball i.1.sector.center i.1.sector.width
  have cover : sphere (0:E) 1 ⊆ ⋃ i : I, V i := by
    intro η hη
    have unit := mem_sphere_zero_iff_norm.mp hη
    have base : ((0:ℝ),((0:E),η)) ∈ a.solver.domain := a.tube_sub
      ⟨⟨neg_lt_zero.mpr (by positivity : 0 < 4*T),(by positivity : (0:ℝ) < 4*T)⟩,
        mem_ball_self (by positivity),mem_ball_zero_iff.mpr (by change ‖η‖ < 5/4; linarith)⟩
    obtain ⟨solver,dom,ft,errEq,profileEq⟩ := RecenterTransport.with_packets a.solver base
    obtain ⟨w,ang,_,footEq,_,sub⟩ := window_for_chart isOpen_ball hg a.pivot_ne solver.chart
      solver.openDomain solver.center (a.regular η (sphere_in_band hη))
    obtain ⟨δ,dpos,near⟩ := Metric.mem_nhds_iff.mp (w.openAngles.mem_nhds ang)
    let width := min (δ/2) (1/16)
    have wp : 0 < width := lt_min (half_pos dpos) (by norm_num)
    have wr : width < δ := (min_le_left ..).trans_lt (half_lt_self dpos)
    let sect : Sector Ω G 0 := ⟨w,η,width,wp,(closedBall_subset_ball wr).trans near⟩
    let j : Prepared Ω G 0 := ⟨η,solver,sect,footEq,sub⟩
    have cone : closedBall η width ⊆ band := (closedBall_subset_closedBall (min_le_right ..)).trans (angles_in_band hη)
    exact mem_iUnion.mpr ⟨⟨j,dom,ft,cone,errEq,profileEq⟩,mem_ball_self wp⟩
  obtain ⟨F,covered⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover V (fun _ => isOpen_ball) cover
  let fam := F.image Subtype.val
  have covers (η : E) (hη : η ∈ sphere (0:E) 1) : ∃ j ∈ fam, η ∈ ball j.sector.center j.sector.width := by
    obtain ⟨i,h⟩ := mem_iUnion.mp (covered hη)
    obtain ⟨hi,hx⟩ := mem_iUnion.mp h
    exact ⟨i.1,Finset.mem_image_of_mem _ hi,hx⟩
  have cyl (j : Prepared Ω G 0) (hj : j ∈ fam) : closedBall (0:E) (2*b) ×ˢ
      closedBall j.sector.center j.sector.width ⊆ admissible j.solver.domain T := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    intro q hq
    apply (admissible_iff i.1.solver.openDomain T q).2
    intro t ht
    rw [i.2.1]
    rw [uIcc_of_le hT.le] at ht
    have radius := mem_closedBall_zero_iff.mp hq.1
    have freq := mem_closedBall_zero_iff.mp (i.2.2.2.1 hq.2).1
    exact a.tube_sub ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
      mem_ball_zero_iff.mpr (by change ‖q.1‖ < 3*d/4; linarith),
      mem_ball_zero_iff.mpr (by change ‖q.2‖ < 5/4; linarith)⟩
  have exit_window (j : Prepared Ω G 0) (hj : j ∈ fam) (x : E) (hx : x ∈ ball 0 k)
      (η : E) (hη : η ∈ closedBall j.sector.center j.sector.width) :
      foot j.solver.chart (T,(x,η)) ∉ closedBall (0:E) (2*b) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    rw [i.2.2.1]
    exact (a.late T ⟨le_rfl,by linarith⟩ x (ball_subset_closedBall (ball_subset_ball (by linarith : k ≤ 2*b) hx))
      η (i.2.2.2.1 hη)).2
  refine ⟨⟨fam,T,b,k,χ,hT,hk,kb,sχ,one,off,covers,cyl,exit_window⟩,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact i.2.2.2.2.1
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact i.2.2.2.2.2

theorem atlas_with_error {G : E → W} {R T d b k : ℝ} (a : TransportData G R T d b)
    (hg : ContDiffOn ℝ ord G (ball 0 R)) (hT : 0 < T) (hd : 0 < d) (bd : b ≤ d/4)
    (hk : 0 < k) (kb : k < b) (χ : E → ℝ) (sχ : ContDiff ℝ ord χ)
    (one : ∀ x ∈ ball (0:E) k, χ x = 1) (off : ∀ x ∉ closedBall (0:E) (2*b), χ x = 0) :
    ∃ u : Atlas (ball 0 R) G 0 (sphere 0 1), u.T = T ∧ u.r = b ∧ u.inner = k ∧ u.cutoff = χ ∧
      ∀ j ∈ u.family, ModeField.error j.solver = ModeField.error a.solver := by
  obtain ⟨u,clock,radius,inner,cut,err,_⟩ := atlas_with_packets a hg hT hd bd hk kb χ sχ one off
  exact ⟨u,clock,radius,inner,cut,err⟩

theorem atlas {G : E → W} {R T d b k : ℝ} (a : TransportData G R T d b)
    (hg : ContDiffOn ℝ ord G (ball 0 R)) (hT : 0 < T) (hd : 0 < d) (bd : b ≤ d/4)
    (hk : 0 < k) (kb : k < b) (χ : E → ℝ) (sχ : ContDiff ℝ ord χ)
    (one : ∀ x ∈ ball (0:E) k, χ x = 1) (off : ∀ x ∉ closedBall (0:E) (2*b), χ x = 0) :
    ∃ u : Atlas (ball 0 R) G 0 (sphere 0 1), u.T = T ∧ u.r = b ∧ u.inner = k ∧ u.cutoff = χ := by
  obtain ⟨u,clock,radius,inner,cut,_⟩ := atlas_with_error a hg hT hd bd hk kb χ sχ one off
  exact ⟨u,clock,radius,inner,cut⟩

theorem atlases_at_reference {O F a} (ref : Reference O F a) :
    ∃ (R ε k T b : ℝ) (χ : E → ℝ), 0 < R ∧ 0 < ε ∧ 0 < k ∧ 0 < T ∧ k < b ∧
      ball (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        (∀ x ∈ ball 0 R, (pivot G x).det ≠ 0) ∧
        ∃ u : Atlas (ball 0 R) G 0 (sphere 0 1), u.T = T ∧ u.r = b ∧ u.inner = k ∧ u.cutoff = χ := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,sub,common⟩ := UniformReferencePhase.transport_at_reference ref
  obtain ⟨χ,k,sχ,hk,kb,one,off⟩ := choose_cutoff (0:E) hb
  refine ⟨R,ε,k,T,b,χ,hR,he,hk,hT,kb,sub,?_⟩
  intro G hg close
  obtain ⟨data⟩ := common G hg close
  exact ⟨data.pivot_ne,atlas data hg hT hd bd hk kb χ sχ one off⟩

theorem modes_at_reference {O F a} (ref : Reference O F a) :
    ∃ R ε k : ℝ, 0 < R ∧ 0 < ε ∧ 0 < k ∧ ball (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∀ v : E, Nonempty (RegularizedModes.Modes G 0 k (sphere 0 1) v) := by
  obtain ⟨R,ε,k,_,_,_,hR,he,hk,_,_,sub,common⟩ := atlases_at_reference ref
  refine ⟨R,ε,k,hR,he,hk,sub,?_⟩
  intro G hg close v
  obtain ⟨piv,atls,_,_,inner,_⟩ := common G hg close
  rw [← inner]
  exact RegularizedModes.build atls isOpen_ball hg piv v

end
end Conformal49.CommonModeAtlas
