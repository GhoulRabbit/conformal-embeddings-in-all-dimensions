import Conformal49.PhaseEscape

/-! A finite common time and physical domain for all frequencies in a compact set. -/
namespace Conformal49.PhaseCover
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi PhaseEscape
open scoped Topology ContDiff
noncomputable section

structure Sector (Ω : Set E) (G : E → W) (x₀ : E) where
  window : Window Ω G x₀
  center : X
  width : ℝ
  positive : 0 < width
  angular_sub : Metric.closedBall center width ⊆ window.angles

private theorem small_on_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, r < f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,less⟩ := ih (fun j h => hf j (Finset.mem_insert_of_mem h))
    have h := hf i (Finset.mem_insert_self _ _)
    refine ⟨min r (f i/2),lt_min hr (half_pos h),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|old
    · exact (min_le_right _ _).trans_lt (half_lt_self h)
    · exact (min_le_left _ _).trans_lt (less _ old)

theorem common_cylinder {Ω : Set E} {G : E → W} {x₀ : E} (F : Finset (Sector Ω G x₀)) :
    ∃ T r : ℝ, 0 < T ∧ 0 < r ∧ ∀ i ∈ F,
      2*T < i.window.T ∧ 2*r < i.window.radius ∧
      (∀ t ∈ Icc 0 (2*T), ∀ x ∈ Metric.closedBall x₀ (2*r),
        ∀ η ∈ Metric.closedBall i.center i.width,
        (t,(x,η)) ∈ Ioo (-i.window.T) i.window.T ×ˢ (Metric.ball x₀ i.window.radius ×ˢ i.window.angles)) ∧
      ∀ t ∈ Icc T (2*T), ∀ x ∈ Metric.ball x₀ (2*r), ∀ η ∈ Metric.closedBall i.center i.width,
        i.window.Y (t,(x,η)) ∉ Metric.closedBall x₀ (2*r) := by
  classical
  obtain ⟨T,hT,tinyT⟩ := small_on_finset F (fun i => i.window.T/2)
    (fun i _ => half_pos i.window.positiveT)
  obtain ⟨r,hr,tinyR⟩ := small_on_finset F
    (fun i => min (i.window.radius/2) (T/(8*(‖i.window.L‖+1))))
    (fun i _ => lt_min (half_pos i.window.positiveR) (div_pos hT (by positivity)))
  refine ⟨T,r,hT,hr,?_⟩
  intro i hi
  have time : 2*T < i.window.T := by linarith only [tinyT i hi]
  obtain ⟨rlo,rhi⟩ := lt_min_iff.mp (tinyR i hi)
  have size : 2*r < i.window.radius := by linarith only [rlo]
  have gap := (lt_div_iff₀ (by positivity : 0 < 8*(‖i.window.L‖+1))).mp rhi
  refine ⟨time,size,?_,?_⟩
  · intro t ht x hxt η hη
    exact ⟨⟨(neg_lt_zero.mpr i.window.positiveT).trans_le ht.1,ht.2.trans_lt time⟩,
      Metric.closedBall_subset_ball size hxt,i.angular_sub hη⟩
  · intro t ht x hxt η hη
    apply i.window.separated size.le hxt (i.angular_sub hη) (hT.le.trans ht.1) (ht.2.trans_lt time)
    nlinarith only [gap,ht.1]

theorem finite_windows {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω)
    {K : Set X} (compact : IsCompact K) (regular : ∀ η ∈ K, gradient (principalCoefficient G x₀,η) ≠ 0) :
    ∃ (F : Finset (Sector Ω G x₀)) (T r : ℝ), 0 < T ∧ 0 < r ∧
      (∀ η ∈ K, ∃ i ∈ F, η ∈ Metric.ball i.center i.width) ∧ ∀ i ∈ F,
      2*T < i.window.T ∧ 2*r < i.window.radius ∧
      (∀ t ∈ Icc 0 (2*T), ∀ x ∈ Metric.closedBall x₀ (2*r),
        ∀ η ∈ Metric.closedBall i.center i.width,
        (t,(x,η)) ∈ Ioo (-i.window.T) i.window.T ×ˢ (Metric.ball x₀ i.window.radius ×ˢ i.window.angles)) ∧
      ∀ t ∈ Icc T (2*T), ∀ x ∈ Metric.ball x₀ (2*r), ∀ η ∈ Metric.closedBall i.center i.width,
        i.window.Y (t,(x,η)) ∉ Metric.closedBall x₀ (2*r) := by
  classical
  let I := Sector Ω G x₀
  let V (i : I) := Metric.ball i.center i.width
  have cover : K ⊆ ⋃ i : I, V i := by
    intro η hη
    obtain ⟨w,hw⟩ := exists_window op hg piv hx η (regular _ hη)
    obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp (w.openAngles.mem_nhds hw)
    let i : I := ⟨w,η,δ/2,half_pos hd,(Metric.closedBall_subset_ball (half_lt_self hd)).trans ball⟩
    exact mem_iUnion.mpr ⟨i,Metric.mem_ball_self (half_pos hd)⟩
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover V (fun _ => Metric.isOpen_ball) cover
  obtain ⟨T,r,hT,hr,common⟩ := common_cylinder F
  refine ⟨F,T,r,hT,hr,?_,common⟩
  intro η hη
  obtain ⟨i,h⟩ := mem_iUnion.mp (hF hη)
  obtain ⟨hi,h⟩ := mem_iUnion.mp h
  exact ⟨i,hi,h⟩

/-- All derivatives of the whole finite phase family are bounded on the same
closed time-space cylinder and closed frequency sectors. -/
theorem jet_bounds {Ω : Set E} {G : E → W} {x₀ : E} (F : Finset (Sector Ω G x₀)) (T r : ℝ)
    (domains : ∀ i ∈ F, ∀ t ∈ Icc 0 (2*T), ∀ x ∈ Metric.closedBall x₀ (2*r),
      ∀ η ∈ Metric.closedBall i.center i.width,
        (t,(x,η)) ∈ Ioo (-i.window.T) i.window.T ×ˢ (Metric.ball x₀ i.window.radius ×ˢ i.window.angles))
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ F, ∀ t ∈ Icc 0 (2*T), ∀ x ∈ Metric.closedBall x₀ (2*r),
      ∀ η ∈ Metric.closedBall i.center i.width,
      ‖iteratedFDeriv ℝ n i.window.S (t,(x,η))‖ +
      ‖iteratedFDeriv ℝ n i.window.Y (t,(x,η))‖ +
      ‖iteratedFDeriv ℝ n i.window.K (t,(x,η))‖ ≤ C := by
  classical
  let C (i : Sector Ω G x₀) := Icc 0 (2*T) ×ˢ (Metric.closedBall x₀ (2*r) ×ˢ Metric.closedBall i.center i.width)
  let q (i : Sector Ω G x₀) (z : TimePhase) :=
    ‖iteratedFDeriv ℝ n i.window.S z‖ + ‖iteratedFDeriv ℝ n i.window.Y z‖ + ‖iteratedFDeriv ℝ n i.window.K z‖
  have bound (i : Sector Ω G x₀) (hi : i ∈ F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ C i, q i z ≤ M := by
    have co : IsCompact (C i) := isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have op : IsOpen (Ioo (-i.window.T) i.window.T ×ˢ (Metric.ball x₀ i.window.radius ×ˢ i.window.angles)) :=
      isOpen_Ioo.prod (Metric.isOpen_ball.prod i.window.openAngles)
    have sub : C i ⊆ Ioo (-i.window.T) i.window.T ×ˢ (Metric.ball x₀ i.window.radius ×ˢ i.window.angles) :=
      fun z h => domains i hi z.1 h.1 z.2.1 h.2.1 z.2.2 h.2.2
    have cont : ContinuousOn (q i) (C i) := by
      have leN : (n:WithTop ℕ∞) ≤ ord := WithTop.coe_le_coe.mpr le_top
      have hs := i.window.solves.1.continuousOn_iteratedFDerivWithin leN op.uniqueDiffOn
      have hy := i.window.solves.2.1.continuousOn_iteratedFDerivWithin leN op.uniqueDiffOn
      have hk := i.window.solves.2.2.1.continuousOn_iteratedFDerivWithin leN op.uniqueDiffOn
      apply ((hs.norm.add hy.norm).add hk.norm).mono sub |>.congr
      intro z hz
      dsimp only [q,Pi.add_apply]
      simp only [iteratedFDerivWithin_of_isOpen n op (sub hz)]
    obtain ⟨M,b⟩ := (co.image_of_continuousOn cont).bddAbove
    exact ⟨max 0 M,le_max_left _ _,fun z hz => (b (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩
  choose M nonneg each using bound
  refine ⟨∑ i ∈ F.attach, M i.1 i.2,Finset.sum_nonneg (fun i _ => nonneg i.1 i.2),?_⟩
  intro i hi t ht x hx η hη
  exact (each _ hi (t,(x,η)) ⟨ht,hx,hη⟩).trans
    (Finset.single_le_sum (f := fun i : {q // q ∈ F} => M i.1 i.2) (fun i _ => nonneg i.1 i.2) (F.mem_attach ⟨i,hi⟩))

end
end Conformal49.PhaseCover
