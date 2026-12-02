import Conformal49.NewtonMetricError
import Conformal49.NewtonRawFilter
import Conformal49.NewtonLocalForcing

/-! The fixed geometric data for the iteration, obtained from the actual
analytic reference. The radii, admissible neighborhood, finite losses and
inverse constants are all fixed before the target metric is chosen. -/
namespace Conformal49.NewtonFrame
open Set Filter Metric TorusFourier PhysicalJetBounds NewtonPacket
open ReferenceOperator ReferenceFourOriginal Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 950000

structure Frame where
  R : ℝ
  ρ : ℝ
  t : ℝ
  c : ℝ
  η : ℝ
  l : ℝ
  k : ℕ
  L : ℕ
  posR : 0 < R
  cpos : 0 < c
  ηpos : 0 < η
  lpos : 0 < l
  balls : 2*c ≤ t ∧ t ≤ ρ ∧ ρ ≤ R
  chart : BallChart.Chart 0 t
  coord : ∀ x ∈ ball 0 (2*c), chart.pos (descend x) = x
  F : E → W
  a : E → ℝ
  sf : ContDiffOn ℝ ∞ F (ball 0 R)
  sa : ContDiffOn ℝ ∞ a (ball 0 R)
  positive : ∀ x ∈ ball 0 ρ, 2*l ≤ a x
  gram : ∀ x ∈ ball 0 R, ∀ i j, metricEntry F a x i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  bounds : ℕ → ℝ
  bounds_nn : ∀ n, 0 ≤ bounds n
  Fbound : ∀ n, JetsOn (ball 0 R) F n (bounds n)
  abound : ∀ n, JetsOn (ball 0 R) a n (bounds n)
  K : ℕ → ℝ → ℝ
  k_nn : ∀ n M, 0 ≤ K n M
  solve : ∀ (G : E → W) (w : E → ℝ), ContDiffOn ℝ ∞ G (ball 0 R) →
    JetsOn (ball 0 R) (G-F) k η → ContDiffOn ℝ ∞ w (ball 0 ρ) →
    (∀ x ∈ ball 0 ρ, l ≤ w x) → MetricExactWindow.Exact G w R ρ t L K

theorem constructed : Nonempty Frame := by
  obtain ⟨O,F,a,ref,R,ρ,t,η,k,L,rp,rhop,rR,tp,tr,ep,dom,nb⟩ := MetricExactWindow.constructed
  let U := splitChart ⁻¹' O
  let w := a ∘ splitChart
  have op : IsOpen U := ref.isOpen.preimage splitChart.continuous
  have fsm : ContDiffOn ℝ ∞ (inChart F) U := (inChart_analytic ref).contDiffOn op.uniqueDiffOn
  have wsm : ContDiffOn ℝ ∞ w U := (ref.factor_analytic.contDiffOn ref.isOpen.uniqueDiffOn).comp
    splitChart.contDiff.contDiffOn (fun _ hx => hx)
  have compact := isCompact_closedBall (0:E) R
  have nn : (closedBall (0:E) R).Nonempty := ⟨0,mem_closedBall_self rp.le⟩
  obtain ⟨x₀,hx₀,small⟩ := compact.exists_isMinOn nn (wsm.continuousOn.mono dom)
  let l := w x₀/2
  have wp : 0 < w x₀ := ref.positive _ (dom hx₀)
  have lp : 0 < l := half_pos wp
  choose C cn cap using fun n => FiniteModelFamily.compact_jets U op (inChart F) fsm _ compact dom n
  choose D dn dap using fun n => FiniteModelFamily.compact_jets U op w wsm _ compact dom n
  obtain ⟨d⟩ := BallChart.exists_chart (0:E) tp
  obtain ⟨r,rr,rt,core⟩ := NewtonChartSmoothing.core d
  obtain ⟨K,kn,run⟩ := nb l lp
  refine ⟨{
    R := R, ρ := ρ, t := t, c := r/2, η := η, l := l, k := k, L := L,
    posR := rp, cpos := half_pos rr, ηpos := ep, lpos := lp, balls := ⟨by linarith,tr,rR⟩,
    chart := d, coord := ?_, F := inChart F, a := w, sf := fsm.mono (ball_subset_closedBall.trans dom),
    sa := wsm.mono (ball_subset_closedBall.trans dom), positive := ?_, gram := ?_,
    bounds := fun n => C n + D n, bounds_nn := fun n => add_nonneg (cn n) (dn n),
    Fbound := ?_, abound := ?_, K := K, k_nn := kn, solve := run }⟩
  · simpa only [show 2*(r/2)=r by ring] using core
  · intro x hx
    have le : w x₀ ≤ w x := small (ball_subset_closedBall (ball_subset_ball rR hx))
    dsimp only [l]; linarith
  · intro x hx i j; exact metric_on_chart ref (dom (ball_subset_closedBall hx)) i j
  · intro n j jn x hx
    exact (cap n x (ball_subset_closedBall hx) j jn).trans (le_add_of_nonneg_right (dn n))
  · intro n j jn x hx
    exact (dap n x (ball_subset_closedBall hx) j jn).trans (le_add_of_nonneg_left (cn n))

def level (s : Frame) := s.k+s.L+20
def tolerance (s : Frame) := min 1 (min (s.η/(1+cost s.k)) (s.l/(1+cost 0)))
theorem tolerance_pos (s : Frame) : 0 < tolerance s := by
  apply lt_min zero_lt_one (lt_min (div_pos s.ηpos _) (div_pos s.lpos _)) <;>
    linarith [cost_nonneg s.k,cost_nonneg 0]

def background (s : Frame) (p : Packet) := s.F+field p
def weight (s : Frame) (p : Packet) := s.a+factor p

def bound (s : Frame) (n : ℕ) := s.bounds n+cost n
theorem bound_nn (s : Frame) (n : ℕ) : 0 ≤ bound s n := add_nonneg (s.bounds_nn n) (cost_nonneg n)

private theorem add_guard {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set E}
    (uo : IsOpen U) {f w : E → Y} (sf : ContDiffOn ℝ ∞ f U) (sw : ContDiff ℝ ∞ w)
    {d n : ℕ} {P A B : ℝ} (p1 : 1 ≤ P) (an : 0 ≤ A) (base : JetsOn U f n A)
    (delta : GuardedJets.On univ w d n P B) : GuardedJets.On U (f+w) d n P (A+B) := by
  intro j jn x hx
  have eqn := iteratedFDerivWithin_add_apply' ((sf.of_le (m:=j) (WithTop.coe_le_coe.mpr le_top)) x hx)
    ((sw.contDiffOn.of_le (m:=j) (WithTop.coe_le_coe.mpr le_top)) x hx) uo.uniqueDiffOn hx
  simp only [iteratedFDerivWithin_of_isOpen _ uo hx] at eqn
  change ‖iteratedFDeriv ℝ j (fun y => f y+w y) x‖ ≤ _
  rw [eqn,add_mul]
  exact (norm_add_le ..).trans (add_le_add ((base j jn x hx).trans (le_mul_of_one_le_right an (one_le_pow₀ p1)))
    (delta j jn x (mem_univ _)))

theorem backgrounds (s : Frame) (p : Packet) {P : ℝ} (p1 : 1 ≤ P) (bp : limited p P)
    (valid : size p (level s) < tolerance s) (n : ℕ) :
    GuardedJets.On (ball 0 s.R) (background s p) (level s) n P (bound s n) ∧
    GuardedJets.On (ball 0 s.R) (weight s p) (level s) n P (bound s n) := by
  have le := valid.le.trans (min_le_left ..)
  have jc := NewtonPacket.jets p p1 bp (level s) n
  have bc : cost n*size p (level s) ≤ cost n := mul_le_of_le_one_right (cost_nonneg _) le
  exact ⟨add_guard isOpen_ball s.sf (field_smooth p) p1 (s.bounds_nn n) (s.Fbound n) (GuardedJets.mono_bound
      jc.1 p1 bc),add_guard isOpen_ball s.sa (factor_smooth p) p1 (s.bounds_nn n) (s.abound n)
      (GuardedJets.mono_bound jc.2 p1 bc)⟩

theorem admissible (s : Frame) (p : Packet) {P : ℝ} (p1 : 1 ≤ P) (bp : limited p P)
    (valid : size p (level s) < tolerance s) :
    MetricExactWindow.Exact (background s p) (weight s p) s.R s.ρ s.t s.L s.K := by
  have qn := size_nonneg p (level s)
  have ε := valid.trans_le ((min_le_right ..).trans (min_le_left ..))
  have ℓ := valid.trans_le ((min_le_right ..).trans (min_le_right ..))
  have ec := (lt_div_iff₀ (show 0 < 1+cost s.k by linarith [cost_nonneg s.k])).mp ε
  have lc := (lt_div_iff₀ (show 0 < 1+cost 0 by linarith [cost_nonneg 0])).mp ℓ
  have g := (NewtonPacket.jets p p1 bp (level s) s.k).1
  have a := (NewtonPacket.jets p p1 bp (level s) 0).2
  apply s.solve (background s p) (weight s p) (s.sf.add (field_smooth p).contDiffOn)
  · have eqn : background s p-s.F = field p := by unfold background; abel
    rw [eqn]
    intro j jk x _
    have b := g j jk x (mem_univ _)
    rw [Nat.sub_eq_zero_of_le (by unfold level; omega),pow_zero,mul_one] at b
    linarith
  · exact (s.sa.add (factor_smooth p).contDiffOn).mono (ball_subset_ball s.balls.2.2)
  · intro x hx
    have b := a 0 le_rfl x (mem_univ _)
    simp only [norm_iteratedFDeriv_zero,Nat.zero_sub,pow_zero,mul_one,Real.norm_eq_abs] at b
    have low := (abs_le.mp b).1
    have ap := s.positive x hx
    change s.l ≤ s.a x+factor p x
    linarith

end
end Conformal49.NewtonFrame
