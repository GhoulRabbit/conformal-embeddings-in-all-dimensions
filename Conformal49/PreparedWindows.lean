import Conformal49.FiniteWaves

/-! The same common time and physical ball for the actual amplitude solvers:
a sector carries its generating function, its transport frame and the escape bound. -/
namespace Conformal49.PreparedWindows
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver PhaseEscape PhaseCover
open scoped Topology ContDiff
noncomputable section

structure Prepared (Ω : Set E) (G : E → W) (x₀ : E) where
  frequency : X
  solver : Solver Ω G (x₀,frequency)
  sector : Sector Ω G x₀
  foot_agrees : sector.window.Y = foot solver.chart
  inside : Ioo (-sector.window.T) sector.window.T ×ˢ
    (Metric.ball x₀ sector.window.radius ×ˢ sector.window.angles) ⊆ solver.domain

theorem finite_solvers {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω)
    {K : Set X} (compact : IsCompact K) (regular : ∀ η ∈ K, gradient (principalCoefficient G x₀,η) ≠ 0) :
    ∃ (F : Finset (Prepared Ω G x₀)) (T r : ℝ), 0 < T ∧ 0 < r ∧
      (∀ η ∈ K, ∃ i ∈ F, η ∈ Metric.ball i.sector.center i.sector.width) ∧ ∀ i ∈ F,
      (∀ t ∈ Icc 0 (2*T), ∀ x ∈ Metric.closedBall x₀ (2*r), ∀ η ∈ Metric.closedBall i.sector.center i.sector.width,
        (t,(x,η)) ∈ i.solver.domain) ∧
      ∀ t ∈ Icc T (2*T), ∀ x ∈ Metric.ball x₀ (2*r), ∀ η ∈ Metric.closedBall i.sector.center i.sector.width,
        foot i.solver.chart (t,(x,η)) ∉ Metric.closedBall x₀ (2*r) := by
  classical
  let I := Prepared Ω G x₀
  let V (i : I) := Metric.ball i.sector.center i.sector.width
  have cover : K ⊆ ⋃ i : I, V i := by
    intro η hη
    obtain ⟨a⟩ := exists_solver op hg piv (p := (x₀,η)) hx
    obtain ⟨w,ang,_,footEq,_,sub⟩ := window_for_chart op hg piv a.chart a.openDomain a.center (regular _ hη)
    obtain ⟨δ,dpos,inner⟩ := Metric.mem_nhds_iff.mp (w.openAngles.mem_nhds ang)
    let s : Sector Ω G x₀ := ⟨w,η,δ/2,half_pos dpos,(Metric.closedBall_subset_ball (half_lt_self dpos)).trans inner⟩
    let i : I := ⟨η,a,s,footEq,sub⟩
    exact mem_iUnion.mpr ⟨i,Metric.mem_ball_self (half_pos dpos)⟩
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover V (fun _ => Metric.isOpen_ball) cover
  obtain ⟨T,r,tpos,rpos,works⟩ := common_cylinder (F.image Prepared.sector)
  refine ⟨F,T,r,tpos,rpos,?_,?_⟩
  · intro η hη
    obtain ⟨i,h⟩ := mem_iUnion.mp (hF hη)
    obtain ⟨hi,member⟩ := mem_iUnion.mp h
    exact ⟨i,hi,member⟩
  · intro i hi
    obtain ⟨_,_,line,exit⟩ := works i.sector (Finset.mem_image_of_mem _ hi)
    exact ⟨fun t ht x hx η hη => i.inside (line t ht x hx η hη),fun t ht x hx η hη => by
      rw [← i.foot_agrees]
      exact exit t ht x hx η hη⟩

end
end Conformal49.PreparedWindows
