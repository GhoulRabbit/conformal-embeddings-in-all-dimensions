import Conformal49.ScaledJets

/-! Scale bounds for the coefficients of the physical metric differential.
They hold on any compact part of the regular two-jet chart and for every
positive conformal factor separated from zero. -/
namespace Conformal49.MetricCoefficientBounds
open Set Filter Metric Matrix PhysicalJetBounds ScaledJets
open ReferenceNeighborhood (Jet jet rowMap pivotMatrix)
open Schlafli Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4500

abbrev Entry := (Fin 4 × Fin 10) ⊕ (Fin 10 × Fin 10)
def value (k : Entry) (z : Jet) : ℝ :=
  k.elim (fun ij => rowMap z ij.1 ij.2) (fun ij => (pivotMatrix z)⁻¹ ij.1 ij.2)

def regular : Set Jet := {z | (pivotMatrix z).det ≠ 0}

theorem regular_open : IsOpen regular :=
  isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)

private theorem smooth_value (k : Entry) : ContDiffOn ℝ ord (value k) regular := by
  cases k with
  | inl ij => exact contDiffOn_pi.mp (contDiffOn_pi.mp ReferenceNeighborhood.rowMap_smooth ij.1) ij.2
  | inr ij => exact contDiffOn_pi.mp (contDiffOn_pi.mp ReferenceNeighborhood.inverse_smooth ij.1) ij.2

theorem regular_of_pivot (G : E → W) (x : E) (h : (pivot G x).det ≠ 0) : jet G x ∈ regular := by
  have eq := congrArg (fun m : Matrix (Fin 10) (Fin 10) ℝ => m.det ≠ 0) (ReferenceNeighborhood.pivotMatrix_jet G x)
  have z := Eq.mpr eq h
  simp only [regular,Set.mem_setOf_eq]
  with_reducible exact z

theorem physical_entry {U : Set E} (uo : IsOpen U) {G : E → W} (sg : ContDiffOn ℝ ord G U)
    (piv : ∀ x ∈ U, (pivot G x).det ≠ 0) (k : Entry) :
    ContDiffOn ℝ ord (value k ∘ jet G) U :=
  (smooth_value k).comp (ReferenceNeighborhood.jet_smooth uo sg) fun x hx => regular_of_pivot G x (piv x hx)

theorem inverse_entry (G : E → W) (i k : Fin 10) :
    value (.inr (i,k)) ∘ jet G = fun x => (pivot G x)⁻¹ i k := by
  funext x
  have e := congrArg (fun m : Matrix (Fin 10) (Fin 10) ℝ => m⁻¹ i k) (ReferenceNeighborhood.pivotMatrix_jet G x)
  simp only [value,Sum.elim_inr,Function.comp_apply]
  with_reducible exact e

def weight (t : ℝ) := (2*t)⁻¹

private theorem weight_smooth : ContDiffOn ℝ ord weight (Ioi 0) :=
  (contDiffOn_const.mul contDiffOn_id).inv fun t ht => mul_ne_zero (by norm_num) (ne_of_gt ht)

structure Caps (U : Set E) (G : E → W) (a : E → ℝ) (n : ℕ) (Q C : ℝ) : Prop where
  entries : ∀ k, ScaledJets.On U (value k ∘ jet G) n Q C
  scale : ScaledJets.On U a n Q C
  inverseScale : ScaledJets.On U (weight ∘ a) n Q C

theorem uniform (S : Set Jet) (cs : IsCompact S) (reg : S ⊆ regular) (l : ℝ) (lp : 0 < l)
    (n : ℕ) (M : ℝ) (mn : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set E}, IsOpen U → ∀ G : E → W, ContDiffOn ℝ ord G U →
      MapsTo (jet G) U S → ∀ a : E → ℝ, ContDiffOn ℝ ord a U → (∀ x ∈ U, l ≤ a x) →
      ∀ Q ≥ 1, GuardedJets.On U G 2 (n+2) Q M → ScaledJets.On U a n Q M → Caps U G a n Q C := by
  choose D dn model using fun k : Entry =>
    ScaledJets.compact_model (X := E) regular_open (value k) (smooth_value k) S cs reg n M mn
  obtain ⟨B,bn,inv⟩ := ScaledJets.compact_model (X := E) isOpen_Ioi weight weight_smooth
    (Icc l M) isCompact_Icc (fun _ h => lt_of_lt_of_le lp h.1) n M mn
  let J := ∑ k, D k
  have jn : 0 ≤ J := Finset.sum_nonneg fun k _ => dn k
  refine ⟨M+B+J,by positivity,?_⟩
  intro U uo G sg inside a sa low Q q1 raw scale
  have qn := (zero_le_one.trans q1 : 0 ≤ Q)
  have js := ReferenceNeighborhood.jet_smooth uo sg
  have jb : ScaledJets.On U (jet G) n Q M := by
    intro k hk x hx
    have b := GuardedJets.plain raw q1 mn (Nat.add_le_add_right hk 2)
    rw [show k+2-2=k by omega] at b
    exact ReferenceJetControl.second uo sg k (mul_nonneg mn (pow_nonneg qn _)) b k le_rfl x hx
  have range : MapsTo a U (Icc l M) := by
    intro x hx
    have ab := scale 0 (Nat.zero_le _) x hx
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at ab
    exact ⟨low x hx,(le_abs_self _).trans ab⟩
  refine ⟨fun k => ScaledJets.mono (model k uo (jet G) js inside Q q1 jb) le_rfl qn ?_,
    ScaledJets.mono scale le_rfl qn (by linarith),ScaledJets.mono (inv uo a sa range Q q1 scale) le_rfl qn (by linarith)⟩
  exact (Finset.single_le_sum (fun k _ => dn k) (Finset.mem_univ k)).trans (show J ≤ M+B+J by linarith)

private theorem compact_range {Y : Type} [PseudoMetricSpace Y] [ProperSpace Y] {V : Set Y}
    (vo : IsOpen V) {J : E → Y} (jc : ContinuousAt J 0) (reg : J 0 ∈ V) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ R ∧ 0 < ε ∧ ∃ S : Set Y, IsCompact S ∧ S ⊆ V ∧
      ∀ x ∈ ball (0:E) ρ, ∀ y : Y, dist y (J x) ≤ ε → y ∈ S := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds reg)
  obtain ⟨s,sp,near⟩ := Metric.mem_nhds_iff.mp (jc.tendsto.eventually (ball_mem_nhds (J 0) (show 0 < r/4 by linarith)))
  refine ⟨min s R,r/4,lt_min sp hR,min_le_right ..,by linarith,
    closedBall (J 0) (r/2),isCompact_closedBall ..,(closedBall_subset_ball (by linarith : r/2 < r)).trans sub,?_⟩
  intro x hx y nearx
  have close := mem_ball.mp (near (ball_subset_ball (min_le_left s R) hx))
  exact mem_closedBall.mpr ((dist_triangle y (J x) (J 0)).trans (by linarith))

private theorem seed_regular {O F sc} (ref : ReferenceFourOriginal.Reference O F sc) :
    jet (ReferenceOperator.inChart F) 0 ∈ regular := by
  exact regular_of_pivot _ _ (ReferenceOperator.central_pivot (O := O) (F := F) (a := sc) ref)

private theorem second_distance {U : Set E} (uo : IsOpen U) {G A : E → W} (sg : ContDiffOn ℝ ord G U)
    (sa : ContDiffOn ℝ ord A U) {M : ℝ} (mn : 0 ≤ M) (d : JetsOn U (G-A) 2 M) {x : E} (hx : x ∈ U) :
    dist (jet G x) (jet A x) ≤ M := by
  have b := ReferenceJetControl.second uo (sg.sub sa) 0 mn d 0 le_rfl x hx
  rw [norm_iteratedFDeriv_zero] at b
  change ‖jet (G-A) x‖ ≤ M at b
  rw [BackgroundDifferences.second_sub uo sg sa hx] at b
  simpa only [dist_eq_norm,Pi.sub_apply] using b

/-- Ordinary closeness to the seed on an outer ball puts every second jet
in a single compact subset of the regular chart on a smaller ball. -/
theorem seed_range {O F sc} (ref : ReferenceFourOriginal.Reference O F sc) {R : ℝ}
    (hR : 0 < R) (dom : closedBall (0:E) R ⊆ ReferenceOperator.splitChart ⁻¹' O) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ R ∧ 0 < ε ∧ ∃ S : Set Jet, IsCompact S ∧ S ⊆ regular ∧
    ∀ G : E → W, ContDiffOn ℝ ord G (ball 0 R) →
      JetsOn (ball 0 R) (G-ReferenceOperator.inChart F) 2 ε → MapsTo (jet G) (ball 0 ρ) S := by
  let A := ReferenceOperator.inChart F
  have sa : ContDiffOn ℝ ord A (ball (0:E) R) :=
    (ReferenceOperator.inChart_analytic ref).contDiffOn_of_completeSpace.mono (ball_subset_closedBall.trans dom)
  have jc := (ReferenceNeighborhood.jet_smooth isOpen_ball sa).continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self (x := (0:E)) hR))
  obtain ⟨ρ,ε,hρ,sub,he,S,cs,reg,close⟩ := compact_range regular_open jc (seed_regular ref) hR
  refine ⟨ρ,ε,hρ,sub,he,S,cs,reg,?_⟩
  intro G sg diff x hx
  exact close x hx _ (second_distance isOpen_ball sg sa he.le diff (ball_subset_ball sub hx))

end
end Conformal49.MetricCoefficientBounds
