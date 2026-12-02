import Conformal49.PreparedWindows
import Conformal49.ModeField

/-! One cutoff chosen after the common escape time and radius. The same
physical neighborhood and the same finite family cover all orders and all
input frequencies in the prescribed compact set. -/
namespace Conformal49.ModeAtlas
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver PreparedWindows
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

def admissible (U : Set TimePhase) (T : ℝ) := interior {q : PhaseSpace | ∀ t ∈ uIcc 0 T, (t,q) ∈ U}

theorem admissible_iff {U : Set TimePhase} (uo : IsOpen U) (T : ℝ) (p : PhaseSpace) :
    p ∈ admissible U T ↔ ∀ t ∈ uIcc 0 T, (t,p) ∈ U := by
  refine ⟨fun hp => interior_subset hp,?_⟩
  intro line
  have sub : uIcc 0 T ×ˢ ({p} : Set PhaseSpace) ⊆ U := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    have e : q = p := mem_singleton_iff.mp hq
    simpa only [e] using line t ht
  obtain ⟨J,B,_,bo,sJ,inB,rect⟩ := generalized_tube_lemma isCompact_uIcc isCompact_singleton uo sub
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (bo.mem_nhds (inB (mem_singleton p)))
    (fun q hq t ht => rect ⟨sJ ht,hq⟩))

theorem choose_cutoff (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ (χ : E → ℝ) (b : ℝ), ContDiff ℝ ord χ ∧ 0 < b ∧ b < r ∧
      (∀ x ∈ Metric.ball x₀ b, χ x = 1) ∧ ∀ x ∉ Metric.closedBall x₀ (2*r), χ x = 0 := by
  obtain ⟨a,sub,_,sa,_,one⟩ := exists_smooth_tsupport_subset (Metric.ball_mem_nhds x₀ (show 0 < 2*r by linarith))
  let χ (x : E) := Real.smoothTransition (2 * a x)
  have near : ∀ᶠ x in 𝓝 x₀, (1/2:ℝ) < a x :=
    sa.continuous.continuousAt.tendsto (Ioi_mem_nhds (by rw [one]; norm_num))
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨χ,min d r / 2,Real.smoothTransition.contDiff.comp (contDiff_const.mul sa),half_pos (lt_min hd hr),
    (half_lt_self (lt_min hd hr)).trans_le (min_le_right _ _),?_,?_⟩
  · intro x hx
    have small := h (Metric.ball_subset_ball ((half_lt_self (lt_min hd hr)).le.trans (min_le_left _ _)) hx)
    change (1/2:ℝ) < a x at small
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro x hx
    have off : x ∉ tsupport a := fun m => hx (Metric.ball_subset_closedBall (sub m))
    have zero : a x = 0 := (not_mem_tsupport_iff_eventuallyEq.mp off).self_of_nhds
    simp [χ,zero,Real.smoothTransition.zero_of_nonpos]

structure Atlas (Ω : Set E) (G : E → W) (x₀ : E) (K : Set E) where
  family : Finset (Prepared Ω G x₀)
  T : ℝ
  r : ℝ
  inner : ℝ
  cutoff : E → ℝ
  positive : 0 < T
  inner_pos : 0 < inner
  inner_lt : inner < r
  cutSmooth : ContDiff ℝ ord cutoff
  cutOne : ∀ x ∈ Metric.ball x₀ inner, cutoff x = 1
  cutZero : ∀ x ∉ Metric.closedBall x₀ (2*r), cutoff x = 0
  covers : ∀ η ∈ K, ∃ j ∈ family, η ∈ Metric.ball j.sector.center j.sector.width
  cylinder : ∀ j ∈ family, Metric.closedBall x₀ (2*r) ×ˢ Metric.closedBall j.sector.center j.sector.width ⊆
    admissible j.solver.domain T
  exit : ∀ j ∈ family, ∀ x ∈ Metric.ball x₀ inner, ∀ η ∈ Metric.closedBall j.sector.center j.sector.width,
    foot j.solver.chart (T,(x,η)) ∉ Metric.closedBall x₀ (2*r)

theorem exists_atlas {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω)
    {K : Set E} (compact : IsCompact K) (regular : ∀ η ∈ K, gradient (principalCoefficient G x₀,η) ≠ 0) :
    Nonempty (Atlas Ω G x₀ K) := by
  obtain ⟨F,T,r,ht,hr,cover,windows⟩ := finite_solvers op hg piv hx compact regular
  obtain ⟨χ,b,sm,bpos,br,one,zero⟩ := choose_cutoff x₀ hr
  refine ⟨⟨F,T,r,b,χ,ht,bpos,br,sm,one,zero,cover,?_,?_⟩⟩
  · intro j hj p hp
    apply (admissible_iff j.solver.openDomain T p).2
    intro t htime
    rw [uIcc_of_le ht.le] at htime
    exact (windows j hj).1 t ⟨htime.1,by linarith [htime.2]⟩ p.1 hp.1 p.2 hp.2
  · intro j hj x hx η hη
    exact (windows j hj).2 T ⟨le_rfl,by linarith⟩ x (Metric.ball_subset_ball (by linarith : b ≤ 2*r) hx) η hη

namespace Atlas
variable {Ω : Set E} {G : E → W} {x₀ : E} {K : Set E} (a : Atlas Ω G x₀ K)

def profile (v : E) (q : PhaseSpace) := a.cutoff q.1 • v

theorem profile_smooth (v : E) : ContDiff ℝ ord (a.profile v) :=
  (a.cutSmooth.comp contDiff_fst).smul contDiff_const

theorem profile_zero (v : E) (p : PhaseSpace) (off : p.1 ∉ Metric.closedBall x₀ (2*a.r)) :
    a.profile v p = 0 := by simp only [profile,a.cutZero _ off,zero_smul]

theorem on_ball {x : E} (hx : x ∈ Metric.ball x₀ a.inner) : x ∈ Metric.closedBall x₀ (2*a.r) :=
  Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [a.inner_pos,a.inner_lt] : a.inner ≤ 2*a.r) hx)

theorem packet {j : Prepared Ω G x₀} (hj : j ∈ a.family)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    (v : E) {l : ℂ} (nonzero : l ≠ 0) (c : ℂ) (n : ℕ) {η : E} (hη : η ∈ Metric.closedBall j.sector.center j.sector.width) :
    let F := ModeField.field j.solver (a.profile v) a.T l c n η
    (∀ k, ContDiffOn ℝ ord (F k) (Metric.ball x₀ a.inner)) ∧ ∀ x ∈ Metric.ball x₀ a.inner, ∀ i,
      reducedOperator G F x i = (c * (Complex.exp (l * ((η ⬝ᵥ x : ℝ) : ℂ)) * (v i : ℂ) +
        ModeField.error j.solver (a.profile v) a.T l n (x,η) i)).re := by
  let B := admissible j.solver.domain a.T
  have line (q : PhaseSpace) (hq : q ∈ B) := (admissible_iff j.solver.openDomain a.T q).1 hq
  have spatial (x : E) (hx : x ∈ Metric.ball x₀ a.inner) : (x,η) ∈ B := a.cylinder j hj ⟨a.on_ball hx,hη⟩
  refine ⟨fun k => (ModeField.field_smooth j.solver op hg piv isOpen_interior line (a.profile_smooth v).contDiffOn l c n η k).mono spatial,?_⟩
  intro x hx i
  have eqn := ModeField.exact_defect j.solver op hg piv isOpen_interior line Metric.isClosed_closedBall
    (a.profile_smooth v).contDiffOn (fun q _ => a.profile_zero v q) nonzero c n (spatial x hx) (a.exit j hj x hx η hη) i
  simpa only [profile,a.cutOne x hx,one_smul] using eqn

end Atlas
end
end Conformal49.ModeAtlas
