import Conformal49.HamiltonFamily
import Conformal49.CoefficientEstimates

/-! The value and first derivative of the *physical* Hamilton vector field
are controlled on a fixed ball by the reference fourth jet. All frequency
vectors in a bounded set are treated with a single constant. -/
namespace Conformal49.FieldJetBounds
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceNeighborhood (Jet jet coefficients pivotMatrix)
open ReferenceFlow (ThirdJet thirdJet)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

abbrev FourthData := ThirdJet × ℝ
/-- We only need the size of the derivative of the third jet. -/
def fourthData (G : E → W) (x : E) : FourthData := (thirdJet G x, ‖fderiv ℝ (thirdJet G) x‖)
def regular (j : Jet) : Prop := (pivotMatrix j).det ≠ 0

private theorem open_regular : IsOpen {j | regular j} :=
  isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)

theorem chart_energy_smooth : ContDiff ℝ ord polynomial := by
  rw [← contDiffOn_univ]
  apply PivotRegularity.determinant_on (fun z : Coeff × X => pencil z.1 z.2)
  intro i j
  unfold pencil
  apply ContDiffOn.sum
  intro k _
  rw [contDiffOn_univ]
  exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
    (contDiff_fst : ContDiff ℝ ord (Prod.fst : Coeff × X → Coeff)) i) j) k).mul
    (contDiff_pi.mp (contDiff_snd : ContDiff ℝ ord (Prod.snd : Coeff × X → X)) k)

def jetEnergy (w : Jet × E) := polynomial (coefficients w.1,w.2)

private theorem energy_smooth {w : Jet × E} (h : regular w.1) : ContDiffAt ℝ ord jetEnergy w :=
  chart_energy_smooth.contDiffAt.comp w
    (((ReferenceNeighborhood.coefficients_smooth_on_regular.contDiffAt (open_regular.mem_nhds h)).comp w
      contDiffAt_fst).prodMk contDiffAt_snd)

def model (v : ThirdJet × E) : PhaseSpace :=
  (fun i => fderiv ℝ jetEnergy (v.1.1,v.2) (0,unitVector i),
   fun i => -fderiv ℝ jetEnergy (v.1.1,v.2) (v.1.2 (unitVector i),0))

theorem model_smooth {v : ThirdJet × E} (h : regular v.1.1) : ContDiffAt ℝ ord model v := by
  let b (v : ThirdJet × E) := (v.1.1,v.2)
  have sb : ContDiff ℝ ord b := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have der := ((energy_smooth (w := b v) h).fderiv_right (m := ord) (by simp [ord])).comp v sb.contDiffAt
  exact (contDiffAt_pi.mpr fun i => der.clm_apply (g := fun _ => ((0:Jet),unitVector i)) contDiffAt_const).prodMk
    (contDiffAt_pi.mpr fun i => (der.clm_apply
      (((contDiffAt_snd.comp v contDiffAt_fst).clm_apply (g := fun _ => unitVector i) contDiffAt_const).prodMk
        (contDiffAt_const (c := (0:E))))).neg)

theorem third_smooth {U : Set E} (op : IsOpen U) {G : E → W} (hs : ContDiffOn ℝ ord G U)
    {x : E} (hx : x ∈ U) : ContDiffAt ℝ ord (thirdJet G) x := by
  have J := (ReferenceNeighborhood.jet_smooth op hs).contDiffAt (op.mem_nhds hx)
  exact J.prodMk (J.fderiv_right (m := ord) (by simp [ord]))

private theorem opnorm_at {D S T : Type} [TopologicalSpace D]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {g : D → S →L[ℝ] T} {x : D} (hg : ContinuousAt g x) : ContinuousAt (fun y => ‖g y‖) x :=
  hg.norm

theorem fourth_continuous {U : Set E} (op : IsOpen U) {G : E → W} (hs : ContDiffOn ℝ ord G U)
    {x : E} (hx : x ∈ U) : ContinuousAt (fourthData G) x := by
  have j := third_smooth op hs hx
  have dj : ContinuousAt (fderiv ℝ (thirdJet G)) x := (j.fderiv_right (m := 0) (by simp [ord])).continuousAt
  exact j.continuousAt.prodMk (opnorm_at (S := E) (T := ThirdJet) (g := fderiv ℝ (thirdJet G)) dj)

theorem field_eq {U : Set E} (op : IsOpen U) {G : E → W} (hs : ContDiffOn ℝ ord G U)
    {p : PhaseSpace} (hx : p.1 ∈ U) (reg : regular (jet G p.1)) :
    field (energy G) p = model (thirdJet G p.1,p.2) := by
  let J := jet G
  let A := ((fderiv ℝ J p.1).comp (ContinuousLinearMap.fst ℝ E E)).prod (ContinuousLinearMap.snd ℝ E E)
  have dj := ((ReferenceNeighborhood.jet_smooth op hs).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp [ord])
  have db : HasFDerivAt (fun q : PhaseSpace => (J q.1,q.2)) A p :=
    (dj.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have de := ((energy_smooth (w := (J p.1,p.2)) reg).differentiableAt (by simp [ord])).hasFDerivAt.comp p db
  have same : jetEnergy ∘ (fun q : PhaseSpace => (J q.1,q.2)) = energy G :=
    funext fun q => congrArg (fun c => polynomial (c,q.2)) (ReferenceNeighborhood.coefficients_jet G q.1)
  rw [same] at de
  ext1
  · funext i
    change fderiv ℝ (energy G) p (0,unitVector i) = _
    rw [de.fderiv]
    change fderiv ℝ jetEnergy (J p.1,p.2) ((fderiv ℝ J p.1) 0,unitVector i) = _
    rw [map_zero]
    rfl
  · funext i
    change -fderiv ℝ (energy G) p (unitVector i,0) = _
    rw [de.fderiv]
    rfl

def size (v : FourthData × E) : ℝ :=
  max ‖model (v.1.1,v.2)‖ (‖fderiv ℝ model (v.1.1,v.2)‖ * (1+v.1.2))

private theorem size_cont {v : FourthData × E} (h : regular v.1.1.1) : ContinuousAt size v := by
  let b (q : FourthData × E) : ThirdJet × E := (q.1.1,q.2)
  have cb : Continuous b := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have s : ContDiffAt ℝ ord model (b v) := model_smooth h
  have value : ContinuousAt (fun q : FourthData × E => model (b q)) v := s.continuousAt.comp cb.continuousAt
  have deriv : ContinuousAt (fun q : FourthData × E => fderiv ℝ model (b q)) v :=
    (s.fderiv_right (m := 0) (by simp [ord])).continuousAt.comp cb.continuousAt
  have add : Continuous (fun q : FourthData × E => 1+q.1.2) := continuous_const.add
    (continuous_snd.comp continuous_fst)
  have dn := opnorm_at (S := ThirdJet × E) (T := PhaseSpace)
    (g := fun q : FourthData × E => fderiv ℝ model (b q)) deriv
  exact value.norm.max (dn.mul add.continuousAt)

theorem physical_bounds {U : Set E} (op : IsOpen U) {G : E → W} (hs : ContDiffOn ℝ ord G U)
    (reg : ∀ x ∈ U, regular (jet G x)) {p : PhaseSpace} (hx : p.1 ∈ U) :
    ‖field (energy G) p‖ ≤ size (fourthData G p.1,p.2) ∧
    ‖fderiv ℝ (field (energy G)) p‖ ≤ size (fourthData G p.1,p.2) := by
  let J := thirdJet G
  let b (q : PhaseSpace) := (J q.1,q.2)
  let A := ((fderiv ℝ J p.1).comp (ContinuousLinearMap.fst ℝ E E)).prod (ContinuousLinearMap.snd ℝ E E)
  have sj := third_smooth op hs hx
  have db : HasFDerivAt b A p := (((sj.differentiableAt (by simp [ord])).hasFDerivAt.comp p
    hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have d := ((model_smooth (v := b p) (reg _ hx)).differentiableAt (by simp [ord])).hasFDerivAt.comp p db
  have localEq : field (energy G) =ᶠ[𝓝 p] model ∘ b := by
    filter_upwards [continuous_fst.continuousAt.tendsto (op.mem_nhds hx)] with q hq
    exact field_eq op hs hq (reg _ hq)
  have dfield := d.congr_of_eventuallyEq localEq
  have normA : ‖A‖ ≤ 1+‖fderiv ℝ J p.1‖ := by
    apply A.opNorm_le_bound (by positivity)
    intro v
    change max ‖fderiv ℝ J p.1 v.1‖ ‖v.2‖ ≤ _
    refine max_le ?_ ?_
    · apply ((fderiv ℝ J p.1).le_opNorm v.1).trans
      exact mul_le_mul (by linarith) (norm_fst_le v) (norm_nonneg _) (by positivity)
    · simpa only [one_mul] using mul_le_mul (show (1:ℝ) ≤ 1+‖fderiv ℝ J p.1‖ by linarith [norm_nonneg (fderiv ℝ J p.1)])
        (norm_snd_le v) (norm_nonneg _) (by positivity)
  refine ⟨?_,?_⟩
  · rw [field_eq op hs hx (reg _ hx)]
    exact le_max_left _ _
  · rw [dfield.fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left normA (norm_nonneg _))).trans (le_max_right _ _)

theorem fourth_first (G : E → W) (x : E) : (fourthData G x).1 = thirdJet G x := rfl

private theorem regular_fourth (G : E → W) (x : E) (h : (pivot G x).det ≠ 0) :
    regular (fourthData G x).1.1 := by
  unfold regular
  rw [fourth_first,ReferenceFlow.thirdJet_first,ReferenceNeighborhood.pivotMatrix_jet]
  exact h

private theorem open_left {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (p : S → Prop) (h : IsOpen {x | p x}) : IsOpen {w : S × T | p w.1} := h.preimage continuous_fst

attribute [local irreducible] regular

private theorem fourth_regular_open : IsOpen {w : FourthData | regular w.1.1} :=
  open_left (S := ThirdJet) (T := ℝ) (fun w => regular w.1)
    (open_left (S := Jet) (T := E →L[ℝ] Jet) regular open_regular)

private theorem compact_parameter {D Y : Type} [TopologicalSpace D] [TopologicalSpace Y] {U : Set D}
    (uo : IsOpen U) {x : D} (hx : x ∈ U) {B : Set Y} (bc : IsCompact B) (g : D × Y → ℝ)
    (cont : ∀ p : D × Y, p.1 ∈ U → ContinuousAt g p) :
    ∃ V ∈ 𝓝 x, ∃ M > 0, V ⊆ U ∧ ∀ u ∈ V, ∀ y ∈ B, g (u,y) ≤ M := by
  have c : Continuous (fun y : Y => g (x,y)) := continuous_iff_continuousAt.mpr fun y =>
    (cont (x,y) hx).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨C,bd⟩ := bc.exists_bound_of_continuousOn c.continuousOn
  let M := max C 0+1
  let S := {p : D × Y | p.1 ∈ U ∧ g p < M}
  have so : IsOpen S := isOpen_iff_mem_nhds.mpr (fun p hp =>
    inter_mem (continuous_fst.continuousAt.tendsto (uo.mem_nhds hp.1))
      ((cont p hp.1).tendsto (Iio_mem_nhds hp.2)))
  have inside : ({x} : Set D) ×ˢ B ⊆ S := by
    rintro ⟨q,y⟩ ⟨eqn,hy⟩
    obtain rfl := mem_singleton_iff.mp eqn
    exact ⟨hx,((le_abs_self _).trans (bd y hy)).trans_lt (by dsimp [M]; linarith [le_max_left C 0])⟩
  obtain ⟨J,H,jo,_,ctr,bIn,sub⟩ := generalized_tube_lemma isCompact_singleton bc so inside
  refine ⟨J ∩ U,inter_mem (jo.mem_nhds (ctr (mem_singleton x))) (uo.mem_nhds hx),M,?_,inter_subset_right,?_⟩
  · dsimp [M]; linarith [le_max_right C 0]
  · intro q hq y hy; exact (sub ⟨hq.1,bIn hy⟩).2.le

private theorem stable_data (j : FourthData) (reg : regular j.1.1) (R : ℝ) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧ ∀ w ∈ Metric.ball j s, regular w.1.1 ∧
      ∀ y ∈ Metric.closedBall (0:E) R, size (w,y) ≤ M := by
  obtain ⟨V,nh,M,hM,inside,bd⟩ := compact_parameter fourth_regular_open (x := j) reg
    (isCompact_closedBall (0:E) R) size (fun p h => size_cont (v := p) h)
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp nh
  exact ⟨s,M,hs,hM,fun w hw => ⟨inside (sub hw),bd w (sub hw)⟩⟩

private theorem moving_ball (A : E → W) {U : Set E} (dom0 : U ∈ 𝓝 (0:E))
    (cont : ContinuousAt (fourthData A) 0) (pivot0 : (pivot A 0).det ≠ 0) (R : ℝ) :
    ∃ r ε M : ℝ, 0 < r ∧ 0 < ε ∧ 0 < M ∧ Metric.closedBall (0:E) r ⊆ U ∧
      ∃ J : Set ThirdJet, IsCompact J ∧ (∀ j ∈ J, regular j.1) ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (fourthData G x) (fourthData A x) < ε) →
        (∀ x ∈ Metric.ball (0:E) r, thirdJet G x ∈ J) ∧
        ∀ p : PhaseSpace, p.1 ∈ Metric.ball (0:E) r → p.2 ∈ Metric.closedBall (0:E) R →
          regular (jet G p.1) ∧ ‖field (energy G) p‖ ≤ M ∧ ‖fderiv ℝ (field (energy G)) p‖ ≤ M := by
  obtain ⟨s,M,hs,hM,control⟩ := stable_data (fourthData A 0) (regular_fourth A 0 pivot0) R
  let S := Metric.closedBall (fourthData A 0) (s/2)
  let J : Set ThirdJet := Prod.fst '' S
  letI : FiniteDimensional ℝ W := inferInstance
  letI : FiniteDimensional ℝ (Fin 4 → W) := inferInstance
  letI : FiniteDimensional ℝ (Fin 4 → Fin 4 → W) := inferInstance
  letI : FiniteDimensional ℝ Jet := inferInstanceAs (FiniteDimensional ℝ ((Fin 4 → W) × (Fin 4 → Fin 4 → W)))
  letI : FiniteDimensional ℝ (E →L[ℝ] Jet) := inferInstance
  letI : FiniteDimensional ℝ ThirdJet := inferInstanceAs (FiniteDimensional ℝ (Jet × (E →L[ℝ] Jet)))
  letI : FiniteDimensional ℝ FourthData := inferInstanceAs (FiniteDimensional ℝ (ThirdJet × ℝ))
  letI : ProperSpace FourthData := FiniteDimensional.proper ℝ FourthData
  have cs : IsCompact S := isCompact_closedBall _ _
  have fit : S ⊆ Metric.ball (fourthData A 0) s := Metric.closedBall_subset_ball (half_lt_self hs)
  have good (j : ThirdJet) (hj : j ∈ J) : regular j.1 := by
    obtain ⟨v,hv,rfl⟩ := hj
    exact (control v (fit hv)).1
  obtain ⟨q,hq,prev,old⟩ := ReferenceNeighborhood.spatial_ball cont dom0 (half_pos hs)
  let r := q/2
  have hr : 0 < r := half_pos hq
  have dom : Metric.closedBall (0:E) r ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hq)).trans prev
  have outer (x : E) (hx : x ∈ Metric.ball (0:E) r) :=
    old x (Metric.ball_subset_ball (half_le_self hq.le) hx)
  refine ⟨r,(s/2)/2,M,hr,half_pos (half_pos hs),hM,dom,J,cs.image continuous_fst,good,?_⟩
  intro G sg close
  have data (x : E) (hx : x ∈ Metric.ball (0:E) r) :=
    control (fourthData G x) (fit (Metric.ball_subset_closedBall (outer x hx _ (close x hx))))
  have ok (x : E) (hx : x ∈ Metric.ball (0:E) r) : regular (jet G x) := by
    have h := (data x hx).1
    rwa [fourth_first,ReferenceFlow.thirdJet_first] at h
  refine ⟨fun x hx => ⟨fourthData G x,Metric.ball_subset_closedBall (outer x hx _ (close x hx)),rfl⟩,?_⟩
  intro p h₁ h₂
  have top := (data p.1 h₁).2 p.2 h₂
  obtain ⟨v,dv⟩ := physical_bounds Metric.isOpen_ball sg ok (p := p) h₁
  exact ⟨ok _ h₁,v.trans top,dv.trans top⟩

theorem compact_closure_at_reference {O F a} (ref : Reference O F a) (R : ℝ) :
    ∃ r ε M : ℝ, 0 < r ∧ 0 < ε ∧ 0 < M ∧ Metric.closedBall (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∃ J : Set ThirdJet, IsCompact J ∧ (∀ j ∈ J, regular j.1) ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        (∀ x ∈ Metric.ball (0:E) r, thirdJet G x ∈ J) ∧
        ∀ p : PhaseSpace, p.1 ∈ Metric.ball (0:E) r → p.2 ∈ Metric.closedBall (0:E) R →
          regular (jet G p.1) ∧ ‖field (energy G) p‖ ≤ M ∧ ‖fderiv ℝ (field (energy G)) p‖ ≤ M := by
  have ho := ref.isOpen.preimage splitChart.continuous
  have oz : (0:E) ∈ splitChart ⁻¹' O := by simpa using ref.center
  have sm : ContDiffOn ℝ ord (inChart F) (splitChart ⁻¹' O) :=
    (ReferenceOperator.inChart_analytic ref).contDiffOn_of_completeSpace
  exact moving_ball (inChart F) (ho.mem_nhds oz) (fourth_continuous ho sm oz)
    (ReferenceOperator.central_pivot (O := O) (F := F) (a := a) ref) R
theorem compact_at_reference {O F a} (ref : Reference O F a) (R : ℝ) :
    ∃ r ε M : ℝ, 0 < r ∧ 0 < ε ∧ 0 < M ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∃ J : Set ThirdJet, IsCompact J ∧ (∀ j ∈ J, regular j.1) ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        (∀ x ∈ Metric.ball (0:E) r, thirdJet G x ∈ J) ∧
        ∀ p : PhaseSpace, p.1 ∈ Metric.ball (0:E) r → p.2 ∈ Metric.closedBall (0:E) R →
          regular (jet G p.1) ∧ ‖field (energy G) p‖ ≤ M ∧ ‖fderiv ℝ (field (energy G)) p‖ ≤ M := by
  obtain ⟨r,ε,M,hr,he,hm,sub,J,compact,reg,all⟩ := compact_closure_at_reference ref R
  exact ⟨r,ε,M,hr,he,hm,Metric.ball_subset_closedBall.trans sub,J,compact,reg,all⟩

theorem at_reference {O F a} (ref : Reference O F a) (R : ℝ) :
    ∃ r ε M : ℝ, 0 < r ∧ 0 < ε ∧ 0 < M ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        ∀ p : PhaseSpace, p.1 ∈ Metric.ball (0:E) r → p.2 ∈ Metric.closedBall (0:E) R →
          regular (jet G p.1) ∧ ‖field (energy G) p‖ ≤ M ∧ ‖fderiv ℝ (field (energy G)) p‖ ≤ M := by
  obtain ⟨r,ε,M,hr,he,hm,sub,_,_,_,all⟩ := compact_at_reference ref R
  exact ⟨r,ε,M,hr,he,hm,sub,fun G sg close => (all G sg close).2⟩

end
end Conformal49.FieldJetBounds
