import Conformal49.NewtonPairing
import Schlafli.ShrinkingGerm

/-! For a normalized smooth metric, all of its sufficiently small dilates
have common bounds at each derivative order. After the smoothing frequency
has been chosen using those bounds, a further spatial dilation makes the
initial nine derivatives as small as required. -/
namespace Conformal49.NewtonDilation
open Set Filter Metric PhysicalJetBounds NewtonFrame NewtonState NewtonPacket
open Schlafli Schlafli.FourDimReconstruction FourConformalLocal
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1100000

def scaled (G : Tensor) (r : ℝ) : Tensor := fun x => G (r • x)
private def dil (r : ℝ) : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E

private theorem compact_family (s : Frame) {V : Set E} (vo : IsOpen V) (v0 : 0 ∈ V) (G : Tensor)
    (sg : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) V) :
    ∃ r₀ > 0, ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ x ∈ closedBall 0 s.ρ, r • x ∈ V) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x => scaled G r x i j) (ball 0 s.ρ)) ∧
      ∀ n i j, JetsOn (ball 0 s.ρ) (fun x => scaled G r x i j) n (A n) := by
  obtain ⟨b,bp,inside⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds v0)
  let K := closedBall (0:E) (b/2)
  have sub : K ⊆ V := (closedBall_subset_ball (by linarith : b/2 < b)).trans inside
  choose B bn cap using fun n (i j : Fin 4) => FiniteModelFamily.compact_jets V vo
    (fun x => G x i j) (sg i j) K (isCompact_closedBall ..) sub n
  let A := fun n => ∑ i, ∑ j, B n i j
  have big (n i j) : B n i j ≤ A n := (Finset.single_le_sum (fun k _ => bn n i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun k _ => bn n i k)) (Finset.mem_univ i))
  have rn : 0 < s.ρ := by linarith [s.cpos,s.balls.1,s.balls.2.1]
  let r₀ := min 1 ((b/2)/(1+s.ρ))
  refine ⟨r₀,lt_min zero_lt_one (div_pos (half_pos bp) (by linarith)),A,
    fun n => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => bn n i j)),?_⟩
  intro r rp small
  have r1 := small.trans (min_le_left ..)
  have re := (le_div_iff₀ (show 0 < 1+s.ρ by linarith)).mp (small.trans (min_le_right ..))
  have maps (x : E) (hx : x ∈ closedBall 0 s.ρ) : r • x ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    have h := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) rp.le
    linarith
  refine ⟨fun x hx => sub (maps x hx),fun i j => (sg i j).comp (dil r).contDiff.contDiffOn
    (fun x hx => sub (maps x (ball_subset_closedBall hx))),?_⟩
  intro n i j k hk x hx
  have hit := maps x (ball_subset_closedBall hx)
  have contraction (z : E) : ‖dil r z‖ ≤ ‖z‖ := by
    change ‖r • z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    exact mul_le_of_le_one_left (norm_nonneg _) r1
  exact (InverseJetBounds.pull_nonexpansive vo (sg i j) (dil r) contraction k (sub hit)).trans
    ((cap n i j _ hit k hk).trans (big n i j))

theorem normalized (s : Frame) {V : Set E} (vo : IsOpen V) (v0 : 0 ∈ V) (G : Tensor)
    (sg : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) V) (pd : ∀ x ∈ V, (G x).PosDef)
    (base : G 0 = 1) :
    ∃ r > 0, (∀ x ∈ ball 0 s.c, r • x ∈ V) ∧
      ∃ (F : E → Fin 9 → ℝ) (a : E → ℝ), ContDiffOn ℝ ∞ F (ball 0 s.c) ∧
        ContDiffOn ℝ ∞ a (ball 0 s.c) ∧ (∀ x ∈ ball 0 s.c, 0 < a x) ∧ Pairing (scaled G r) F a (ball 0 s.c) := by
  obtain ⟨r₀,rp,A,an,all⟩ := compact_family s vo v0 G sg
  obtain ⟨ε,ep,solve⟩ := NewtonPairing.small_family s A an
  have small (i j : Fin 4) := ShrinkingGerm.small_finite_jet vo v0 (isCompact_closedBall (0:E) s.ρ)
    (f := fun x => G x i j-(1 : Matrix (Fin 4) (Fin 4) ℝ) i j) (by simp [base])
    ((sg i j).sub contDiffOn_const) 9 ep
  have joint := eventually_all.mpr (fun i => eventually_all.mpr (small i))
  have near := (joint.and (gt_mem_nhds rp)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  obtain ⟨r,⟨jets,ru⟩,hr⟩ := (near.and self_mem_nhdsWithin).exists
  have hrp : 0 < r := hr
  obtain ⟨maps,sm,cap⟩ := all r hrp ru.le
  let g : Target s := {
    g := scaled G r, smooth := sm, symm := fun x hx i j => by
      have herm := (pd _ (maps x (ball_subset_closedBall hx))).isHermitian
      simpa only [scaled,Matrix.conjTranspose_apply,star_trivial] using (congrFun (congrFun herm j) i) }
  have data : dataBounds s g A := cap
  have geo (i j : Fin 4) : EqOn (NewtonState.residual s g empty i j)
      (fun y => G (r • y) i j-(1 : Matrix (Fin 4) (Fin 4) ℝ) i j) (ball 0 s.ρ) := by
    intro x hx
    have ref := s.gram x (ball_subset_ball s.balls.2.2 hx) i j
    simp only [NewtonState.residual,background,weight,empty_field,empty_factor,add_zero,ref]
    rfl
  have init : error s g empty 0 ≤ ε := by
    apply error_le ep.le
    intro i j k hk x hx
    have xi := in_source s 0 hx
    have eqn := iteratedFDerivWithin_congr (𝕜 := ℝ) (geo i j) xi k
    simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball xi] at eqn
    exact (congrArg norm eqn).le.trans ((jets i j x (ball_subset_closedBall xi)).2 k hk).le
  have inner : s.c ≤ s.ρ := by linarith [s.cpos,s.balls.1,s.balls.2.1]
  exact ⟨r,hrp,fun x hx => maps x (ball_subset_closedBall (ball_subset_ball inner hx)),solve g data init⟩

theorem local_conformal49 : Schlafli.LocalConformal49 := by
  obtain ⟨s⟩ := NewtonFrame.constructed
  intro Ω p g ho hp hg hpd
  obtain ⟨T,hT,_,hV,hv,base,pd,sm⟩ := MetricNormalization.normalize_metric ho p hp hg hpd
  apply CoordinateTransfer.transfer p T hT
  let V := (MetricNormalization.chart p T) ⁻¹' Ω
  let G := MetricNormalization.pullback g p T
  obtain ⟨r,rp,maps,F,a,sF,sa,ap,eqn⟩ := normalized s hV hv G sm pd base
  let U := ball (0:E) s.c
  have mapsBack : Rescaling.dilatedDomain r U ⊆ V := by
    intro y hy
    have h := maps (r⁻¹ • y) hy
    simpa only [smul_smul,mul_inv_cancel₀ rp.ne',one_smul] using h
  refine solution_of_pairing (Rescaling.dilatedDomain_open (U := U) isOpen_ball r)
    (by simpa [Rescaling.dilatedDomain,U] using (mem_ball_self s.cpos : (0:E) ∈ U)) mapsBack
    (Rescaling.contDiffOn_dilatedMap sF r) (Rescaling.contDiffOn_factor sa r)
    (fun y hy => ap (r⁻¹ • y) hy) (pd 0 hv) ?_
  intro y hy v w
  exact Rescaling.conformal_equation rp.ne' F a (fun x v w => ∑ i, ∑ j, G x i j*v i*w j)
    U (fun x hx => (sF.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    eqn y hy v w

end
end Conformal49.NewtonDilation
