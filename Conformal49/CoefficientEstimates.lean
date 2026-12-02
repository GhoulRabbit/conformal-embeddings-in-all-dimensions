import Conformal49.ReferenceNeighborhood
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! All orders of the geometric principal coefficients on one fixed spatial ball. -/
namespace Conformal49.CoefficientEstimates

open Set Filter Schlafli Schlafli.FourSymbolStability
open Schlafli.FourDimReconstruction (E W ord principalCoefficient)
open ReferenceNeighborhood (Jet jet coefficients pivotMatrix)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open scoped Topology
noncomputable section

private def regular : Set Jet := {z | (pivotMatrix z).det ≠ 0}

private theorem open_regular : IsOpen regular :=
  isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)

private theorem compact_bounds (z : Jet) (hz : z ∈ regular) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℕ → ℝ, ∀ w ∈ Metric.ball z s, w ∈ regular ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k coefficients w‖ ≤ C k := by
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (open_regular.mem_nhds hz)
  let K := Metric.closedBall z (d/2)
  have kr : K ⊆ regular := (Metric.closedBall_subset_ball (half_lt_self hd)).trans sub
  have bound (k : ℕ) : ∃ M : ℝ, ∀ w ∈ K, ‖iteratedFDeriv ℝ k coefficients w‖ ≤ M := by
    have cont : ContinuousOn (fun w => ‖iteratedFDeriv ℝ k coefficients w‖) K := by
      intro w hw
      have smooth := ReferenceNeighborhood.coefficients_smooth_on_regular.contDiffAt (open_regular.mem_nhds (kr hw))
      have kth := smooth.iteratedFDeriv_right (m := 0) (i := k) (by
        rw [zero_add]; exact WithTop.coe_le_coe.mpr le_top)
      exact kth.continuousAt.norm.continuousWithinAt
    obtain ⟨c,hc⟩ := (isCompact_closedBall z (d/2)).bddAbove_image cont
    exact ⟨c,fun w hw => hc (mem_image_of_mem _ hw)⟩
  choose C hC using bound
  exact ⟨d/2,half_pos hd,C,fun w hw =>
    ⟨kr (Metric.ball_subset_closedBall hw),fun k => hC k w (Metric.ball_subset_closedBall hw)⟩⟩

/-- The order of each inner derivative is the size of one partition block.
Consequently a derivative of order n of the two-jet can occur only in a
single-block term when n is positive. -/
def partitionBound (C : ℕ → ℝ) (G : E → W) (x : E) (n : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition n, C c.length * ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) (jet G) x‖

private theorem operator_bound {U : Set E} (ho : IsOpen U) {G : E → W}
    (smooth : ContDiffOn ℝ ord G U) (reg : MapsTo (jet G) U regular) {x : E} (hx : x ∈ U)
    {C : ℕ → ℝ} (bound : ∀ k, ‖iteratedFDeriv ℝ k coefficients (jet G x)‖ ≤ C k) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (principalCoefficient G) x‖ ≤ partitionBound C G x n := by
  let q : FormalMultilinearSeries ℝ Jet Coeff := fun k => iteratedFDeriv ℝ k coefficients (jet G x)
  let p : FormalMultilinearSeries ℝ E Jet := fun k => iteratedFDeriv ℝ k (jet G) x
  have outer := ReferenceNeighborhood.coefficients_smooth_on_regular.ftaylorSeriesWithin open_regular.uniqueDiffOn
  have inner := (ReferenceNeighborhood.jet_smooth ho smooth).ftaylorSeriesWithin ho.uniqueDiffOn
  have eqn := (outer.comp inner reg).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n)
    (WithTop.coe_le_coe.mpr le_top) ho.uniqueDiffOn hx
  have hq : ftaylorSeriesWithin ℝ coefficients regular (jet G x) = q :=
    funext fun k => iteratedFDerivWithin_of_isOpen k open_regular (reg hx)
  have hp : ftaylorSeriesWithin ℝ (jet G) U x = p :=
    funext fun k => iteratedFDerivWithin_of_isOpen k ho hx
  have geo : coefficients ∘ jet G = principalCoefficient G :=
    funext (ReferenceNeighborhood.coefficients_jet G)
  change (ftaylorSeriesWithin ℝ coefficients regular (jet G x)).taylorComp
    (ftaylorSeriesWithin ℝ (jet G) U x) n = iteratedFDerivWithin ℝ n (coefficients ∘ jet G) U x at eqn
  rw [hq,hp,geo,iteratedFDerivWithin_of_isOpen n ho hx] at eqn
  rw [← eqn]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  exact (c.norm_compAlongOrderedFinpartition_le (q c.length) (fun i => p (c.partSize i))).trans
    (mul_le_mul_of_nonneg_right (bound c.length) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

private theorem bounds_on_ball (A : E → W) {U : Set E} (hU : U ∈ 𝓝 (0:E))
    (cont : ContinuousAt (jet A) 0) (hz : jet A 0 ∈ regular) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ U ∧ ∃ C : ℕ → ℝ,
      ∀ (G : E → W), ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (jet G x) (jet A x) < ε) →
        ∀ x ∈ Metric.ball (0:E) r, ∀ n : ℕ,
          ‖iteratedFDeriv ℝ n (principalCoefficient G) x‖ ≤ partitionBound C G x n := by
  obtain ⟨s,hs,C,ub⟩ := compact_bounds _ hz
  obtain ⟨r,hr,sub,localize⟩ := ReferenceNeighborhood.spatial_ball cont hU hs
  refine ⟨r,s/2,hr,half_pos hs,sub,C,?_⟩
  intro G sm close
  have ctrl (x : E) (hx : x ∈ Metric.ball (0:E) r) := ub _ (localize x hx (jet G x) (close x hx))
  exact fun x hx n => operator_bound Metric.isOpen_ball sm (fun w hw => (ctrl w hw).1) hx (ctrl x hx).2 n

private theorem geometric_regular (A : E → W) (x : E) :
    jet A x ∈ regular ↔ (FourDimReconstruction.pivot A x).det ≠ 0 := by
  unfold regular
  rw [mem_setOf_eq,ReferenceNeighborhood.pivotMatrix_jet]

private theorem reference_jet_continuous {O F a} (h : Reference O F a) :
    ContinuousAt (jet (inChart F)) 0 := by
  have ho := h.isOpen.preimage splitChart.continuous
  have hz : (0:E) ∈ splitChart ⁻¹' O := by simpa using h.center
  have hs : ContDiffOn ℝ ord (inChart F) (splitChart ⁻¹' O) :=
    (ReferenceOperator.inChart_analytic h).contDiffOn_of_completeSpace
  exact (ReferenceNeighborhood.jet_smooth ho hs).continuousOn.continuousAt (ho.mem_nhds hz)

/-- One ball, one two-jet tolerance and one sequence of constants for the
spatial derivatives of all orders of every nearby smooth background's coefficients. -/
theorem all_orders_on_fixed_ball {O F a} (h : Reference O F a) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧ ∃ C : ℕ → ℝ,
      ∀ (G : E → W), ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (jet G x) (jet (inChart F) x) < ε) →
        ∀ x ∈ Metric.ball (0:E) r, ∀ n : ℕ,
          ‖iteratedFDeriv ℝ n (principalCoefficient G) x‖ ≤ partitionBound C G x n := by
  have ho := h.isOpen.preimage splitChart.continuous
  have hz : (0:E) ∈ splitChart ⁻¹' O := by simpa using h.center
  exact bounds_on_ball (inChart F) (ho.mem_nhds hz) (reference_jet_continuous h)
    ((geometric_regular (inChart F) 0).2 (ReferenceOperator.central_pivot h))

private theorem single_of_full {n : ℕ} (c : OrderedFinpartition n) (i : Fin c.length)
    (full : c.partSize i = n) (j : Fin c.length) : j = i := by
  have onto := ((Fintype.bijective_iff_injective_and_card (c.emb i)).2
    ⟨(c.emb_strictMono i).injective,by simpa using full⟩).2
  let k : Fin (c.partSize j) := ⟨0,c.partSize_pos j⟩
  obtain ⟨v,eqn⟩ := onto (c.emb j k)
  by_contra neq
  exact c.emb_ne_emb_of_ne (a:=k) (b:=v) neq eqn.symm

private theorem block_product_bound {n : ℕ} (c : OrderedFinpartition n) (d : ℕ → ℝ)
    (dn : ∀ k, 0 ≤ d k) {M : ℝ} (hm : 0 ≤ M) (lower : ∀ k, 0 < k → k < n → d k ≤ M) :
    (∏ j, d (c.partSize j)) ≤ M ^ c.length + d n := by
  classical
  by_cases full : ∃ i, c.partSize i = n
  · obtain ⟨i,hi⟩ := full
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
      (hj (single_of_full c i hi j)).elim),hi]
    exact le_add_of_nonneg_left (pow_nonneg hm _)
  · have hprod : (∏ j, d (c.partSize j)) ≤ ∏ _ : Fin c.length, M :=
      Finset.prod_le_prod (fun i _ => dn _) (fun i _ =>
        lower _ (c.partSize_pos i) (lt_of_le_of_ne (c.partSize_le i) (fun e => full ⟨i,e⟩)))
    exact (by simpa using hprod : (∏ j, d (c.partSize j)) ≤ M ^ c.length).trans
      (le_add_of_nonneg_right (dn n))

/-- A bound affine in the highest derivative. Its coefficient is independent
of the bound on intermediate derivatives, the point and the background. -/
theorem highest_order_on_fixed_ball {O F a} (h : Reference O F a) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∃ (A : ℕ → ℝ → ℝ) (B : ℕ → ℝ), ∀ (G : E → W), ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ x ∈ Metric.ball (0:E) r, dist (jet G x) (jet (inChart F) x) < ε) →
        ∀ x ∈ Metric.ball (0:E) r, ∀ (n : ℕ) (M : ℝ), 0 ≤ M →
          (∀ k : ℕ, 0 < k → k < n → ‖iteratedFDeriv ℝ k (jet G) x‖ ≤ M) →
          ‖iteratedFDeriv ℝ n (principalCoefficient G) x‖ ≤
            A n M + B n * ‖iteratedFDeriv ℝ n (jet G) x‖ := by
  obtain ⟨r,ε,hr,he,dom,C,main⟩ := all_orders_on_fixed_ball h
  let A (n : ℕ) (M : ℝ) := ∑ c : OrderedFinpartition n, |C c.length| * M ^ c.length
  let B (n : ℕ) := ∑ c : OrderedFinpartition n, |C c.length|
  refine ⟨r,ε,hr,he,dom,A,B,?_⟩
  intro G sm close x hx n M hm lower
  apply (main G sm close x hx n).trans
  let d (k : ℕ) := ‖iteratedFDeriv ℝ k (jet G) x‖
  change (∑ c : OrderedFinpartition n, C c.length * ∏ j, d (c.partSize j)) ≤ A n M + B n * d n
  unfold A B
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.prod_nonneg fun j _ => norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (block_product_bound c d (fun _ => norm_nonneg _) hm lower) (abs_nonneg _))

end
end Conformal49.CoefficientEstimates

