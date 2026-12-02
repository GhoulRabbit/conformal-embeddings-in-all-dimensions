import Conformal49.HamiltonJacobi
import Conformal49.UniformFoot
import Conformal49.UniformCutoff

/-! A physical Hamilton--Jacobi chart on a prescribed product of time,
position and frequency. Quantitative bounds on the cutoff field ensure that
the resulting chart actually solves the equations of the original geometry. -/
namespace Conformal49.UniformHamiltonChart
open Set Filter Metric Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000

def initialSet (d : ℝ) : Set PhaseSpace := ball 0 (4*d) ×ˢ ball 0 (3/2)
def terminalSet (d : ℝ) : Set PhaseSpace := ball 0 (2*d) ×ˢ ball 0 (5/4)
def cylinder (T d : ℝ) : Set TimePhase := Ioo (-T) T ×ˢ terminalSet d

def lift (Y : TimePhase → E) (z : TimePhase) : TimePhase := (z.1,(Y z,z.2.2))

private theorem evolve {R M K T d : ℝ} {G : E → W} {f : PhaseSpace → PhaseSpace}
    (a : UniformFlow.Family f K) (hr : 0 < R) (hT : 0 < T) (hd : 0 < d)
    (smallR : d ≤ R/16) (smallF : d ≤ 1/8) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (bg : ContDiffOn ℝ ord G (ball 0 R)) (piv : ∀ x ∈ ball 0 R, (pivot G x).det ≠ 0)
    (equal : EqOn f (field (energy G)) (UniformCutoff.inner R))
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d) :
    ∃ a₀ : Patch (ball 0 R) G ((0:E),(0:E)), a₀.T = T ∧ a₀.B = initialSet d ∧ a₀.ray = a.flow := by
  let B := initialSet d
  let U := Ioo (-T) T ×ˢ B
  have t0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have near : U ⊆ UniformFlow.strip K := fun z hz => (clock z.1 hz.1).1.trans (by norm_num)
  have inner (z : TimePhase) (hz : z ∈ U) : a.flow z ∈ UniformCutoff.inner R := by
    have bd := (a.displacement M hM speed z (near hz)).trans_lt (clock z.1 hz.1).2
    have diffx := (norm_fst_le (a.flow z-z.2)).trans_lt bd
    have diffη := (norm_snd_le (a.flow z-z.2)).trans_lt bd
    have xb := hz.2.1
    have ηb := hz.2.2
    rw [mem_ball_zero_iff] at xb ηb
    have x1 := norm_sub_norm_le (a.flow z).1 z.2.1
    have η1 := norm_sub_norm_le (a.flow z).2 z.2.2
    change ‖(a.flow z).1-z.2.1‖ < d at diffx
    change ‖(a.flow z).2-z.2.2‖ < d at diffη
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith),mem_closedBall_zero_iff.mpr (by linarith)⟩
  have inside (z : TimePhase) (hz : z ∈ U) : (a.flow z).1 ∈ ball 0 R :=
    closedBall_subset_ball (half_lt_self hr) (inner z hz).1
  have ode (z : TimePhase) (hz : z ∈ U) :
      HasDerivAt (fun t => a.flow (t,z.2)) (field (energy G) (a.flow z)) z.1 :=
    (a.derivative z (near hz)).congr_deriv (equal (inner z hz))
  have hH : ContDiffOn ℝ ord (energy G) (ball (0:E) R ×ˢ univ) :=
    moving_determinant_smooth isOpen_ball bg piv
  have ez (z : TimePhase) (hz : z ∈ U) : energy G (a.flow z) = energy G z.2 := by
    have de (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt (fun t : ℝ => energy G (a.flow (t,z.2))) 0 s := by
      have mem : (s,z.2) ∈ U := ⟨hs,hz.2⟩
      have hit : a.flow (s,z.2) ∈ ball (0:E) R ×ˢ (univ : Set E) := ⟨inside _ mem,mem_univ _⟩
      have diff := ((hH.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hit)).differentiableAt (by simp [ord])).hasFDerivAt
      exact (diff.comp_hasDerivAt s (ode (s,z.2) mem)).congr_deriv (ReferenceRays.field_conserves (energy G) (a.flow (s,z.2)))
    have val := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (de s hs).differentiableAt.differentiableWithinAt) (fun s hs => (de s hs).deriv) hz.1 t0
    exact val.trans (congrArg (energy G) (a.initial z.2))
  refine ⟨⟨B,T,a.flow,isOpen_ball.prod isOpen_ball,⟨mem_ball_self (by positivity),mem_ball_self (by norm_num)⟩,
    hT,a.smooth.mono near,fun p _ => a.initial p,fun z hz => ⟨inside z hz,ez z hz,ode z hz⟩⟩,rfl,rfl,rfl⟩

/-- The time, the two spatial radii, and the frequency radius are already
fixed when the field is supplied. -/
theorem chart_data {R M K T d : ℝ} {G : E → W} {f : PhaseSpace → PhaseSpace}
    (a : UniformFlow.Family f K) (c : UniformFoot.Inverse a) (hr : 0 < R) (hT : 0 < T) (hd : 0 < d)
    (smallR : d ≤ R/16) (smallF : d ≤ 1/8) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (bg : ContDiffOn ℝ ord G (ball 0 R)) (piv : ∀ x ∈ ball 0 R, (pivot G x).det ≠ 0)
    (equal : EqOn f (field (energy G)) (UniformCutoff.inner R))
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d) :
    ∃ (a₀ : Patch (ball 0 R) G ((0:E),(0:E))) (c₀ : a₀.Inverse),
      a₀.T = T ∧ a₀.B = initialSet d ∧ a₀.ray = a.flow ∧ c₀.lift = lift c.foot ∧
      c₀.U = cylinder T d ∧ HamiltonJacobi.foot c₀ = c.foot ∧
      Generates (ball 0 R) G (cylinder T d) (phase c₀) c.foot (momentum c₀) := by
  obtain ⟨a₀,wt,wb,flow⟩ := evolve a hr hT hd smallR smallF hM speed bg piv equal clock
  let U := cylinder T d
  have sub : U ⊆ UniformFoot.domain K := fun z hz => (clock z.1 hz.1).1
  let L := lift c.foot
  have smooth : ContDiffOn ℝ ord L U :=
    contDiffOn_fst.prodMk ((c.smooth.mono sub).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have inside (z : TimePhase) (hz : z ∈ U) : L z ∈ a₀.strip := by
    have bd := (c.displacement M hM speed (sub hz)).trans_lt (clock z.1 hz.1).2
    have xb := mem_ball_zero_iff.mp hz.2.1
    have other := norm_sub_norm_le (c.foot z) z.2.1
    rw [norm_sub_rev] at other
    change L z ∈ Ioo (-a₀.T) a₀.T ×ˢ a₀.B
    rw [wt,wb]
    refine ⟨hz.1,mem_ball_zero_iff.mpr (by change ‖c.foot z‖ < 4*d; linarith),?_⟩
    exact ball_subset_ball (by norm_num : (5/4:ℝ) ≤ 3/2) hz.2.2
  have ctr : ((0:ℝ),((0:E),(0:E))) ∈ U :=
    ⟨⟨neg_lt_zero.mpr hT,hT⟩,mem_ball_self (by positivity),mem_ball_self (by norm_num)⟩
  have zc : L (0,(0,0)) = (0,(0,0)) := Prod.ext rfl (Prod.ext (c.initial 0 0) rfl)
  have right (z : TimePhase) (hz : z ∈ U) : a₀.projection (L z) = z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    rotate_left
    · rfl
    change (a₀.ray (z.1,(c.foot z,z.2.2))).1 = z.2.1
    rw [flow]
    exact c.reaches z (sub hz)
  let c₀ : a₀.Inverse := ⟨U,L,isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball),ctr,zc,smooth,inside,right⟩
  exact ⟨a₀,c₀,wt,wb,flow,rfl,rfl,rfl,generates isOpen_ball bg piv c₀⟩

theorem chart {R M K T d : ℝ} {G : E → W} {f : PhaseSpace → PhaseSpace}
    (a : UniformFlow.Family f K) (c : UniformFoot.Inverse a) (hr : 0 < R) (hT : 0 < T) (hd : 0 < d)
    (smallR : d ≤ R/16) (smallF : d ≤ 1/8) (hM : 0 ≤ M) (speed : ∀ p, ‖f p‖ ≤ M)
    (bg : ContDiffOn ℝ ord G (ball 0 R)) (piv : ∀ x ∈ ball 0 R, (pivot G x).det ≠ 0)
    (equal : EqOn f (field (energy G)) (UniformCutoff.inner R))
    (clock : ∀ t ∈ Ioo (-T) T, |t| * K < 1/4 ∧ |t| * M < d) :
    ∃ (a₀ : Patch (ball 0 R) G ((0:E),(0:E))) (c₀ : a₀.Inverse),
      c₀.U = cylinder T d ∧ HamiltonJacobi.foot c₀ = c.foot ∧
      Generates (ball 0 R) G (cylinder T d) (phase c₀) c.foot (momentum c₀) := by
  obtain ⟨r,u,_,_,_,_,chartU,foot_eq,laws⟩ :=
    chart_data a c hr hT hd smallR smallF hM speed bg piv equal clock
  exact ⟨r,u,chartU,foot_eq,laws⟩

end
end Conformal49.UniformHamiltonChart
