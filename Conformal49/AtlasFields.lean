import Conformal49.AtlasError
import Conformal49.FieldOrder
import Conformal49.SliceJets

/-! Uniform solution-field and defect bounds in the physical variables for
each finite transport expansion. -/
namespace Conformal49.ModeAtlas.Atlas
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver PreparedWindows OscillatoryEstimates
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

variable {Ω : Set E} {G : E → W} {x₀ : E} {K : Set E} (a : Atlas Ω G x₀ K)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
include op hg piv

theorem profile_bound (v : E) (n s : ℕ) (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ a.family, ∀ r ≥ 1, ∀ x ∈ Metric.closedBall x₀ (2*a.r),
      ∀ η ∈ Metric.closedBall j.sector.center j.sector.width,
        ‖iteratedFDeriv ℝ s (FieldOrder.profile j.solver (a.profile v) a.T n i r) (x,η)‖ ≤ C * r^s := by
  classical
  have each (j : Prepared Ω G x₀) (hj : j ∈ a.family) :=
    (FieldOrder.profile_order j.solver op hg piv (a.profile_smooth v).contDiffOn isOpen_interior
      (fun q hq => (admissible_iff j.solver.openDomain a.T q).1 hq) n i).jets _
      ((isCompact_closedBall x₀ (2*a.r)).prod (isCompact_closedBall j.sector.center j.sector.width))
      (a.cylinder j hj) s
  choose M nn bound using each
  let C := ∑ k ∈ a.family.attach, M k.1 k.2
  refine ⟨C,Finset.sum_nonneg (fun k _ => nn k.1 k.2),?_⟩
  intro j hj r hr x hx η hη
  have h : M j hj ≤ C := Finset.single_le_sum (f := fun k : {j // j ∈ a.family} => M k.1 k.2)
    (fun k _ => nn k.1 k.2) (a.family.mem_attach ⟨j,hj⟩)
  simpa only [Nat.zero_add] using (bound j hj r hr (x,η) ⟨hx,hη⟩).trans (mul_le_mul_of_nonneg_right h (by positivity))

omit op hg piv in
private def sectorFor (η : K) : {j // j ∈ a.family} := ⟨(a.covers η η.2).choose,(a.covers η η.2).choose_spec.1⟩

omit op hg piv in
private theorem angle (η : K) : (η:E) ∈ Metric.closedBall (a.sectorFor η).1.sector.center (a.sectorFor η).1.sector.width :=
  Metric.ball_subset_closedBall (a.covers η η.2).choose_spec.2

def profileAt (v : E) (n : ℕ) (η : K) (r : ℝ) (i : Fin 4) (x : E) :=
  FieldOrder.profile (a.sectorFor η).1.solver (a.profile v) a.T n i r (x,η)

def defectAt (v : E) (n : ℕ) (η : K) (r : ℝ) (i : Fin 4) (x : E) :=
  ModeField.error (a.sectorFor η).1.solver (a.profile v) a.T (frequency r) n (x,η) i

omit op hg piv in
theorem defectAt_of_common {p : PhaseSpace} (s : Solver Ω G p)
    (same : ∀ j ∈ a.family, ModeField.error j.solver = ModeField.error s)
    (v : E) (n : ℕ) (η : K) (r : ℝ) (i : Fin 4) (x : E) :
    a.defectAt v n η r i x = ModeField.error s (a.profile v) a.T (frequency r) n (x,η) i := by
  unfold defectAt
  rw [same _ (a.sectorFor η).2]

omit op hg piv in
theorem profileAt_of_common {p : PhaseSpace} (s : Solver Ω G p)
    (same : ∀ j ∈ a.family, FieldOrder.profile j.solver = FieldOrder.profile s)
    (v : E) (n : ℕ) (η : K) (r : ℝ) (i : Fin 4) (x : E) :
    a.profileAt v n η r i x = FieldOrder.profile s (a.profile v) a.T n i r (x,η) := by
  unfold profileAt
  rw [same _ (a.sectorFor η).2]

private theorem both_joint (v : E) (n : ℕ) (j : Prepared Ω G x₀) {r : ℝ} (hr : 1 ≤ r) (i : Fin 4) :
    let B := admissible j.solver.domain a.T
    ContDiffOn ℝ ord (FieldOrder.profile j.solver (a.profile v) a.T n i r) B ∧
    ContDiffOn ℝ ord (fun q => ModeField.error j.solver (a.profile v) a.T (frequency r) n q i) B := by
  let B := admissible j.solver.domain a.T
  have line (q : PhaseSpace) (hq : q ∈ B) := (admissible_iff j.solver.openDomain a.T q).1 hq
  refine ⟨(FieldOrder.profile_order j.solver op hg piv (a.profile_smooth v).contDiffOn isOpen_interior line n i).smooth r hr,?_⟩
  have residual := ModeDecay.smooth_residual j.solver op hg piv (a.profile_smooth v).contDiffOn (frequency r) n i
  have integral : ContDiffOn ℝ ord (ParameterIntegral.integral a.T
      (fun z => FiniteWaves.residual j.solver (AmplitudeHierarchy.history j.solver (a.profile v) n) (frequency r) z i)) B :=
    fun p hp => (ParameterIntegral.local_data j.solver.openDomain residual (line p hp)).1.contDiffWithinAt
  exact integral.div_const _

theorem smooth_pair (v : E) (n : ℕ) (η : K) {r : ℝ} (hr : 1 ≤ r) (i : Fin 4) :
    ContDiffOn ℝ ord (a.profileAt v n η r i) (Metric.ball x₀ a.inner) ∧
    ContDiffOn ℝ ord (a.defectAt v n η r i) (Metric.ball x₀ a.inner) := by
  let j := a.sectorFor η
  have pair := a.both_joint op hg piv v n j.1 hr i
  have inc : MapsTo (fun x : E => (x,(η:E))) (Metric.ball x₀ a.inner) (admissible j.1.solver.domain a.T) :=
    fun _ hx => a.cylinder j.1 j.2 ⟨a.on_ball hx,a.angle η⟩
  have sm : ContDiffOn ℝ ord (fun x : E => (x,(η:E))) (Metric.ball x₀ a.inner) := contDiffOn_id.prodMk contDiffOn_const
  exact ⟨pair.1.comp sm inc,pair.2.comp sm inc⟩

theorem packet_identity (v : E) (n : ℕ) (η : K) {r : ℝ} (hr : 1 ≤ r) (c : ℂ)
    {x : E} (hx : x ∈ Metric.ball x₀ a.inner) (i : Fin 4) :
    reducedOperator G (fun k y => (c * a.profileAt v n η r k y).re) x i =
      (c * (oscillation r ((η:E) ⬝ᵥ x) * (v i : ℂ) + a.defectAt v n η r i x)).re := by
  let j := a.sectorFor η
  have nz : frequency r ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_frequency (by linarith)]; linarith)
  have h := (a.packet j.2 op hg piv v nz c n (a.angle η)).2 x hx i
  have eqf : ModeField.field j.1.solver (a.profile v) a.T (frequency r) c n η =
      fun k y => (c * a.profileAt v n η r k y).re := by
    funext k y
    simp only [ModeField.field,profileAt,FieldOrder.profile,div_eq_mul_inv,mul_assoc,j]
  rw [eqf] at h
  exact h

theorem both_bounds (v : E) (n s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : K) (r : ℝ), 1 ≤ r →
    ∀ i : Fin 4, ∀ x ∈ Metric.ball x₀ a.inner,
      ‖iteratedFDeriv ℝ s (a.profileAt v n η r i) x‖ ≤ C * r^s ∧
      ‖iteratedFDeriv ℝ s (a.defectAt v n η r i) x‖ ≤ C * r^s / r^(n+1) := by
  classical
  choose A nn aBound using a.profile_bound op hg piv v n s
  choose B nm bBound using a.uniform_error op hg piv v n s
  let C := ∑ i : Fin 4, (A i+B i)
  refine ⟨C,Finset.sum_nonneg (fun i _ => add_nonneg (nn i) (nm i)),?_⟩
  intro η r hr i x hx
  let j := a.sectorFor η
  have reg :=  a.both_joint op hg piv v n j.1 hr i
  have atx : (x,(η:E)) ∈ admissible j.1.solver.domain a.T := a.cylinder j.1 j.2 ⟨a.on_ball hx,a.angle η⟩
  have one : A i+B i ≤ C := Finset.single_le_sum (fun k _ => add_nonneg (nn k) (nm k)) (Finset.mem_univ i)
  have aC : A i ≤ C := (le_add_of_nonneg_right (nm i)).trans one
  have bC : B i ≤ C := (le_add_of_nonneg_left (nn i)).trans one
  refine ⟨(SliceJets.bound isOpen_interior reg.1 s atx).trans ((aBound i j.1 j.2 r hr x (a.on_ball hx) η (a.angle η)).trans ?_),
    (SliceJets.bound isOpen_interior reg.2 s atx).trans ((bBound i j.1 j.2 r hr x (a.on_ball hx) η (a.angle η)).trans ?_)⟩ <;> gcongr

end
end Conformal49.ModeAtlas.Atlas
