import Conformal49.HamiltonJacobi

/-! Quantitative departure of the starting point in the plane-wave phase. -/
namespace Conformal49.PhaseEscape
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open HamiltonFamily HamiltonJacobi
open scoped Topology ContDiff
noncomputable section

theorem generates_mono {Ω : Set E} {G : E → W} {U V : Set TimePhase} {S Y K}
    (h : Generates Ω G U S Y K) (sub : V ⊆ U) : Generates Ω G V S Y K :=
  ⟨h.1.mono sub,h.2.1.mono sub,h.2.2.1.mono sub,
    fun p hp => h.2.2.2.1 p (sub hp),fun z hz => h.2.2.2.2 z (sub hz)⟩

theorem foot_speed {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {p : PhaseSpace} {a : Patch Ω G p} (c : a.Inverse) :
    fderiv ℝ (foot c) (0,p) (1,0) = -gradient (principalCoefficient G p.1,p.2) := by
  let b := fderiv ℝ c.lift (0,p) (1,0)
  have dl := ((c.smooth.contDiffAt (c.openU.mem_nhds c.center)).differentiableAt (by simp [ord])).hasFDerivAt
  have footD : fderiv ℝ (foot c) (0,p) (1,0) = b.2.1 :=
    congrArg (fun D : TimePhase →L[ℝ] E => D (1,0)) dl.snd.fst.fderiv
  have inv := c.lift_derivative c.center ((1,0) : TimePhase)
  change (b.1,(fderiv ℝ a.pos (c.lift (0,p)) b,b.2.2)) = (1,0) at inv
  rw [c.base_lift] at inv
  have t := congrArg (fun u : TimePhase => u.1) inv
  change b.1 = 1 at t
  have x := congrArg (fun u : TimePhase => u.2.1) inv
  change fderiv ℝ a.pos (0,p) b = 0 at x
  have at0 : ((0:ℝ),p) ∈ a.strip := ⟨a.zero_time,a.center⟩
  have dr := ((a.smooth.contDiffAt (a.open_strip.mem_nhds at0)).differentiableAt (by simp [ord])).hasFDerivAt
  have data : fderiv ℝ a.pos (0,p) b = (fderiv ℝ a.ray (0,p) b).1 :=
    congrArg (fun D : TimePhase →L[ℝ] E => D b) dr.fst.fderiv
  have col := a.initial_columns a.center b.1 b.2
  rw [Prod.eta,t,one_smul] at col
  rw [data,col] at x
  change (field (energy G) p).1 + b.2.1 = 0 at x
  have speed : (field (energy G) p).1 = gradient (principalCoefficient G p.1,p.2) :=
    PhaseCoordinates.position_speed op hg piv (a.initial_inside a.center) _
  rw [speed] at x
  rw [footD]
  exact eq_neg_of_add_eq_zero_right x

/-- Each window is a jointly smooth solution on a genuine product, with a
fixed linear functional witnessing uniform backward travel of the footpoint. -/
structure Window (Ω : Set E) (G : E → W) (x₀ : E) where
  angles : Set X
  openAngles : IsOpen angles
  T : ℝ
  radius : ℝ
  positiveT : 0 < T
  positiveR : 0 < radius
  S : TimePhase → ℝ
  Y : TimePhase → E
  K : TimePhase → E
  L : E →L[ℝ] ℝ
  solves : Generates Ω G (Ioo (-T) T ×ˢ (Metric.ball x₀ radius ×ˢ angles)) S Y K
  velocity : ∀ z ∈ Ioo (-T) T ×ˢ (Metric.ball x₀ radius ×ˢ angles),
    L (fderiv ℝ Y z (1,0)) < -(1/2:ℝ)

theorem window_for_chart {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ η : E} {a : Patch Ω G (x₀,η)} (c : a.Inverse)
    {U : Set TimePhase} (uo : IsOpen U) (ubase : ((0:ℝ),(x₀,η)) ∈ U)
    (nz : gradient (principalCoefficient G x₀,η) ≠ 0) :
    ∃ w : Window Ω G x₀, η ∈ w.angles ∧ w.S = phase c ∧ w.Y = foot c ∧ w.K = momentum c ∧
      Ioo (-w.T) w.T ×ˢ (Metric.ball x₀ w.radius ×ˢ w.angles) ⊆ U := by
  have law := generates op hg piv c
  let v := gradient (principalCoefficient G x₀,η)
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact nz (funext h)
  let L : E →L[ℝ] ℝ := (v j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j
  have lv : L v = 1 := inv_mul_cancel₀ hj
  let base : TimePhase := (0,(x₀,η))
  have dc := (law.2.1.contDiffAt (c.openU.mem_nhds c.center)).fderiv_right (m := ord) (by simp [ord])
  have joint : ContinuousAt (fun z => L (fderiv ℝ (foot c) z (1,0))) base :=
    L.continuous.continuousAt.comp (dc.clm_apply (g := fun _ => ((1,0) : TimePhase)) contDiffAt_const).continuousAt
  have val : L (fderiv ℝ (foot c) base (1,0)) < -(1/2:ℝ) := by
    rw [foot_speed op hg piv c,map_neg,lv]; norm_num
  let V := {z : TimePhase | L (fderiv ℝ (foot c) z (1,0)) < -(1/2:ℝ)}
  have near : V ∈ 𝓝 base := joint.tendsto (Iio_mem_nhds val)
  obtain ⟨J,B,jo,zo,bo,pb,rect⟩ := mem_nhds_prod_iff'.mp (inter_mem (inter_mem (c.openU.mem_nhds c.center) (uo.mem_nhds ubase)) near)
  obtain ⟨D,A,hD,xD,hA,ηA,rectB⟩ := mem_nhds_prod_iff'.mp (bo.mem_nhds pb)
  obtain ⟨T,hT,tin⟩ := Metric.mem_nhds_iff.mp (jo.mem_nhds zo)
  obtain ⟨r,hr,rin⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds xD)
  have agree : Ioo (-T) T ×ˢ (Metric.ball x₀ r ×ˢ A) ⊆ (c.U ∩ U) ∩ V := by
    rintro ⟨t,x,k⟩ ⟨tt,xx,kk⟩
    exact rect ⟨tin (Metric.mem_ball.mpr (by change dist t 0 < T; rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr tt)),
      rectB ⟨rin xx,kk⟩⟩
  exact ⟨⟨A,hA,T,r,hT,hr,_,_,_,L,generates_mono law (fun _ h => (agree h).1.1),
    fun _ h => (agree h).2⟩,ηA,rfl,rfl,rfl,fun _ h => (agree h).1.2⟩

theorem exists_window {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω) (η : X)
    (nz : gradient (principalCoefficient G x₀,η) ≠ 0) :
    ∃ w : Window Ω G x₀, η ∈ w.angles := by
  obtain ⟨a⟩ := exists_patch op hg piv (p₀ := (x₀,η)) hx
  obtain ⟨c⟩ := a.exists_inverse
  obtain ⟨w,hw,_⟩ := window_for_chart op hg piv c c.openU c.center nz
  exact ⟨w,hw⟩

namespace Window
variable {Ω : Set E} {G : E → W} {x₀ : E} (w : Window Ω G x₀)

/-- The starting point has moved by a definite signed amount. In particular
compactly supported transport data can be cut off in time without a returning ray. -/
theorem backward {x η : E} (hx : x ∈ Metric.ball x₀ w.radius) (hη : η ∈ w.angles)
    {t : ℝ} (ht : 0 ≤ t) (hT : t < w.T) :
    w.L (w.Y (t,(x,η)) - x) ≤ -(t/2) := by
  let f (s : ℝ) := w.L (w.Y (s,(x,η))) + s/2
  let S := Ioo (-w.T) w.T ×ˢ (Metric.ball x₀ w.radius ×ˢ w.angles)
  have so : IsOpen S := isOpen_Ioo.prod (Metric.isOpen_ball.prod w.openAngles)
  have dz (s : ℝ) (hs : s ∈ Ioo (-w.T) w.T) :
      HasDerivAt f (w.L (fderiv ℝ w.Y (s,(x,η)) (1,0)) + 1/2) s := by
    have h : (s,(x,η)) ∈ S := ⟨hs,hx,hη⟩
    have dy := Patch.time_direction ((w.solves.2.1.contDiffAt (so.mem_nhds h)).differentiableAt (by simp [ord]))
    exact (w.L.hasFDerivAt.comp_hasDerivAt s dy).add ((hasDerivAt_id' s).div_const 2)
  have dec : AntitoneOn f (Ioo (-w.T) w.T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun s h => (dz s h).continuousAt.continuousWithinAt
    · exact fun s h => (dz s (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro s h
      have hs := interior_subset h
      rw [(dz s hs).deriv]
      linarith only [w.velocity (s,(x,η)) ⟨hs,hx,hη⟩]
  have zero : (0:ℝ) ∈ Ioo (-w.T) w.T := ⟨neg_lt_zero.mpr w.positiveT,w.positiveT⟩
  have endt : t ∈ Ioo (-w.T) w.T := ⟨zero.1.trans_le ht,hT⟩
  have first := (w.solves.2.2.2.1 (x,η) ⟨zero,hx,hη⟩).2.1
  have cmp := dec zero endt ht
  change w.L (w.Y (t,(x,η))) + t/2 ≤ w.L (w.Y (0,(x,η))) + 0/2 at cmp
  rw [first] at cmp
  rw [map_sub]; linarith only [cmp]

theorem separated {x η : E} {t r : ℝ} (hr : r ≤ w.radius) (hx : x ∈ Metric.ball x₀ r)
    (hη : η ∈ w.angles) (ht : 0 ≤ t) (hT : t < w.T) (gap : 4 * (‖w.L‖+1) * r ≤ t) :
    w.Y (t,(x,η)) ∉ Metric.closedBall x₀ r := by
  intro hy
  let y := w.Y (t,(x,η))
  have endx : ‖x - x₀‖ < r := by simpa only [← dist_eq_norm] using Metric.mem_ball.mp hx
  have start : ‖y-x₀‖ ≤ r := by simpa only [← dist_eq_norm] using Metric.mem_closedBall.mp hy
  have near : ‖y-x‖ < 2*r := calc
    ‖y-x‖ ≤ ‖y-x₀‖ + ‖x-x₀‖ := by simpa [sub_sub_sub_cancel_right] using norm_sub_le (y-x₀) (x-x₀)
    _ < 2*r := by linarith
  have bound := w.L.le_opNorm (y-x)
  have low := w.backward (Metric.ball_subset_ball hr hx) hη ht hT
  change w.L (y-x) ≤ -(t/2) at low
  rw [Real.norm_eq_abs] at bound
  have left := neg_le_abs (w.L (y-x))
  have rp : 0 < r := (norm_nonneg _).trans_lt endx
  have m := mul_le_mul_of_nonneg_left near.le (norm_nonneg w.L)
  nlinarith only [low,bound,left,gap,rp,m]
end Window
end
end Conformal49.PhaseEscape
