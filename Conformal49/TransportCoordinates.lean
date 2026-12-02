import Conformal49.PhaseAdvection

/-! The scalar transport derivative is the time derivative in Hamiltonian
initial-value coordinates. The charts are genuine two-sided inverses locally. -/
namespace Conformal49.TransportCoordinates
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi PhaseAdvection
open ReferenceRays (PhaseSpace)
open scoped Topology ContDiff
noncomputable section
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} {a : Patch Ω G p₀} (c : a.Inverse)

private theorem projected_right {z : TimePhase} (hz : z ∈ c.U) (v : TimePhase) :
    fderiv ℝ a.projection (c.lift z) (fderiv ℝ c.lift z v) = v := by
  rw [a.projection_derivative (c.inside z hz)]
  exact c.lift_derivative hz v

private theorem projection_injective {z : TimePhase} (hz : z ∈ c.U) :
    Function.Injective (fderiv ℝ a.projection (c.lift z)) := by
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ a.projection (c.lift z)).toLinearMap)).mpr
  exact fun v => ⟨fderiv ℝ c.lift z v,projected_right c hz v⟩

theorem straightens (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {z : TimePhase} (hz : z ∈ c.U) :
    fderiv ℝ c.lift z (drift G (phase c) z) = (1,0) := by
  apply projection_injective c hz
  rw [projected_right c hz,a.projection_derivative (c.inside z hz)]
  let u := c.lift z
  have sm := ((a.smooth.contDiffAt (a.open_strip.mem_nhds (c.inside z hz))).differentiableAt (by simp [ord])).hasFDerivAt
  have vel : fderiv ℝ a.pos u (1,0) = (ReferenceRays.field (PhaseRays.energy G) (a.ray u)).1 :=
    (congrArg (fun L : TimePhase →L[ℝ] E => L (1,0)) sm.fst.fderiv).trans (congrArg Prod.fst (a.time_column (c.inside z hz)))
  have x : a.pos u = z.2.1 := congrArg (fun w : TimePhase => w.2.1) (c.reaches z hz)
  have eqn : a.ray u = (z.2.1,momentum c z) := Prod.ext x rfl
  have law := generates op hg piv c
  change (1,(gradient (principalCoefficient G z.2.1,OscillatoryWords.covector (phase c) z),0)) =
    (1,(fderiv ℝ a.pos u (1,0),0))
  rw [momentum_eq law hz,vel,eqn,PhaseCoordinates.position_speed op hg piv (law.2.2.2.2 z hz).1]

theorem pulls_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {z : TimePhase} (hz : z ∈ c.U) {v : TimePhase → V} (dv : DifferentiableAt ℝ v (c.lift z)) :
    fderiv ℝ (v ∘ c.lift) z (drift G (phase c) z) = fderiv ℝ v (c.lift z) (1,0) := by
  have dc := (c.smooth.contDiffAt (c.openU.mem_nhds hz)).differentiableAt (by simp [ord])
  rw [(dv.hasFDerivAt.comp z dc.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    straightens c op hg piv hz]

/-- Both the identity of the inverse and regularity of its image hold on one
open neighborhood of the whole initial parameter, prior to choosing any cutoff. -/
theorem local_left :
    ∀ᶠ q in 𝓝 ((0:ℝ),p₀), q ∈ a.strip ∧ a.projection q ∈ c.U ∧ c.lift (a.projection q) = q := by
  let z : TimePhase := (0,p₀)
  have hz : z ∈ a.strip := ⟨a.zero_time,a.center⟩
  have at0 : a.projection z = z := by simp [z,Patch.projection,Patch.pos,a.initial _ a.center]
  let D := fderiv ℝ a.projection z
  have inj : Function.Injective D := by
    simpa only [D,z,c.base_lift] using projection_injective c c.center
  have sur : Function.Surjective D := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have sm := a.smooth_projection.contDiffAt (a.open_strip.mem_nhds hz)
  have diff : HasFDerivAt a.projection e.toContinuousLinearMap z := sm.differentiableAt (by simp [ord]) |>.hasFDerivAt
  have one : 1 ≤ ord := by simp [ord]
  let chart := sm.toPartialHomeomorph a.projection diff one
  have src : z ∈ chart.source := sm.mem_toPartialHomeomorph_source diff one
  have here := chart.open_source.mem_nhds src
  have far : Tendsto a.projection (𝓝 z) (𝓝 z) := by simpa only [at0] using sm.continuousAt.tendsto
  have back : Tendsto c.lift (𝓝 z) (𝓝 z) := by
    simpa only [z,c.base_lift] using (c.smooth.contDiffAt (c.openU.mem_nhds c.center)).continuousAt.tendsto
  filter_upwards [a.open_strip.mem_nhds hz,far (c.openU.mem_nhds c.center),here,far (back here)] with q hq pq iq iq'
  exact ⟨hq,pq,chart.injOn iq' iq (c.reaches _ pq)⟩

end
end Conformal49.TransportCoordinates
