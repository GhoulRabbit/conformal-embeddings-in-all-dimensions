import Conformal49.ReferenceOperator

/-! Uniform reconstruction and characteristic regularity for all nearby background
two-jets of the constructed analytic immersion on a single spatial ball. -/
namespace Conformal49.ReferenceNeighborhood
open Matrix Set Filter
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceOperator
open ReferenceFourOriginal (Reference)
open scoped InnerProductSpace Topology
noncomputable section
set_option maxRecDepth 4000

abbrev Jet := (Fin 4 → W) × (Fin 4 → Fin 4 → W)

def jet (F : E → W) (x : E) : Jet :=
  (fun i => directional F i x, fun i j => directional (directional F i) j x)

private def second (z : Jet) (i j : Fin 4) : Fin 10 → ℝ :=
  row (z.2 i j) ⟪z.1 i, z.1 j⟫_ℝ

def pivotMatrix (z : Jet) : Matrix (Fin 10) (Fin 10) ℝ :=
  Fin.append (fun i => row (z.1 i) 0) (fun s => second z (sliceI s) (sliceJ s))

private def lastMatrix (z : Jet) : Matrix (Fin 4) (Fin 10) ℝ :=
  fun i => second z i 3

private def basisTensor (i j p q : Fin 4) : ℝ :=
  (axis i p * axis j q + axis i q * axis j p)/2

def coefficients (z : Jet) : Coeff := fun l i j =>
  ((lastMatrix z * (pivotMatrix z)⁻¹) *ᵥ
    Fin.append (0 : E) (fun k => basisTensor i j (sliceI k) (sliceJ k))) l - basisTensor i j l 3

theorem pivotMatrix_jet (F : E → W) (x : E) : pivotMatrix (jet F x) = pivot F x := rfl

private theorem lastMatrix_jet (F : E → W) (x : E) : lastMatrix (jet F x) = remaining F x := by
  funext i k
  rfl

theorem coefficients_jet (F : E → W) (x : E) :
    coefficients (jet F x) = principalCoefficient F x := by
  funext l i j
  simp only [coefficients, principalCoefficient, reducedSymbol, reducedRows, lastMatrix_jet,
    pivotMatrix_jet, basisTensor, Pi.sub_apply]

private theorem row_cont {Y : Type*} [TopologicalSpace Y] {u : Y → W} {b : Y → ℝ}
    (hu : Continuous u) (hb : Continuous b) : Continuous fun y => row (u y) (b y) := by
  apply continuous_pi
  intro k
  induction k using Fin.lastCases with
  | last => simpa only [FourDimReconstruction.row, Fin.lastCases_last] using hb
  | cast i =>
    simpa only [FourDimReconstruction.row, Fin.lastCases_castSucc] using
      (continuous_apply i).comp ((EuclideanSpace.equiv (Fin 9) ℝ).continuous.comp hu)

private theorem first_cont (i : Fin 4) : Continuous (fun z : Jet => z.1 i) :=
  (continuous_apply i).comp continuous_fst

private theorem second_cont (i j : Fin 4) : Continuous fun z => second z i j :=
  row_cont ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
    ((first_cont i).inner (first_cont j))

theorem pivotMatrix_continuous : Continuous pivotMatrix := by
  apply continuous_pi
  intro k
  refine Fin.addCases (m:=4) (n:=6) (fun i => ?_) (fun s => ?_) k
  · simpa only [pivotMatrix, Fin.append_left] using row_cont (first_cont i) (continuous_const (y:=(0:ℝ)))
  · simpa only [pivotMatrix, Fin.append_right] using second_cont (sliceI s) (sliceJ s)

private theorem last_continuous : Continuous lastMatrix := continuous_pi fun i => second_cont i 3

theorem coefficients_continuousAt {z : Jet} (reg : (pivotMatrix z).det ≠ 0) :
    ContinuousAt coefficients z := by
  have invc : ContinuousAt (fun w => (pivotMatrix w)⁻¹) z :=
    (continuousAt_matrix_inv (pivotMatrix z) (by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun t => Ring.inverse_eq_inv t]
      exact continuousAt_inv₀ reg)).comp pivotMatrix_continuous.continuousAt
  have product : ContinuousAt (fun w => lastMatrix w * (pivotMatrix w)⁻¹) z :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (last_continuous.continuousAt.prodMk invc)
  refine continuousAt_pi.mpr fun l => continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  let v := Fin.append (0 : E) (fun k => basisTensor i j (sliceI k) (sliceJ k))
  have mulVecCont : Continuous (fun A : Matrix (Fin 4) (Fin 10) ℝ => A *ᵥ v) :=
    continuous_id.matrix_mulVec continuous_const
  exact ((continuous_apply l).continuousAt.comp (mulVecCont.continuousAt.comp product)).sub continuousAt_const

/-- The four remaining rows expressed in the ten pivot rows. -/
def rowMap (z : Jet) : Fin 4 → Fin 10 → ℝ := lastMatrix z * (pivotMatrix z)⁻¹

theorem rowMap_jet (G : E → W) (x : E) :
    rowMap (jet G x) = remaining G x * (pivot G x)⁻¹ := by
  rw [rowMap,lastMatrix_jet,pivotMatrix_jet]

theorem rowMap_and_inverse_smooth :
    ContDiffOn ℝ ord rowMap {z : Jet | (pivotMatrix z).det ≠ 0} ∧
    ContDiffOn ℝ ord (fun z (i k : Fin 10) => (pivotMatrix z)⁻¹ i k) {z : Jet | (pivotMatrix z).det ≠ 0} := by
  let U := {z : Jet | (pivotMatrix z).det ≠ 0}
  have first (i : Fin 4) : ContDiffOn ℝ ord (fun z : Jet => z.1 i) U :=
    ((contDiff_apply ℝ W i).comp contDiff_fst).contDiffOn
  have entry {A : Jet → W} {t : Jet → ℝ} (ha : ContDiffOn ℝ ord A U)
      (ht : ContDiffOn ℝ ord t U) (k : Fin 10) : ContDiffOn ℝ ord (fun z => row (A z) (t z) k) U := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simpa only [FourDimReconstruction.row, Fin.lastCases_last] using ht
    · simpa only [FourDimReconstruction.row, Fin.lastCases_castSucc] using (contDiffOn_euclidean.mp ha j)
  have row2 (i j : Fin 4) (k : Fin 10) : ContDiffOn ℝ ord (fun z => second z i j k) U :=
    entry ((contDiff_apply_apply ℝ W i j).comp contDiff_snd).contDiffOn ((first i).inner ℝ (first j)) k
  have pivotEntry (b k : Fin 10) : ContDiffOn ℝ ord (fun z => pivotMatrix z b k) U := by
    refine Fin.addCases (m:=4) (n:=6) (fun i => ?_) (fun s => ?_) b
    · simpa only [pivotMatrix, Fin.append_left] using entry (first i) (contDiffOn_const (c := (0 : ℝ))) k
    · simpa only [pivotMatrix, Fin.append_right] using row2 (sliceI s) (sliceJ s) k
  have invEntry := PivotRegularity.inverse_entry_on pivotMatrix pivotEntry (fun _ h => h)
  refine ⟨?_,contDiffOn_pi.mpr fun l => contDiffOn_pi.mpr fun k => invEntry l k⟩
  refine contDiffOn_pi.mpr fun l => contDiffOn_pi.mpr fun k => ?_
  change ContDiffOn ℝ ord (fun z => ∑ b, lastMatrix z l b * (pivotMatrix z)⁻¹ b k) U
  exact ContDiffOn.sum (fun b _ => (row2 l 3 b).mul (invEntry b k))

theorem rowMap_smooth :
    ContDiffOn ℝ ord rowMap {z : Jet | (pivotMatrix z).det ≠ 0} :=
  rowMap_and_inverse_smooth.1

theorem inverse_smooth :
    ContDiffOn ℝ ord (fun z (i k : Fin 10) => (pivotMatrix z)⁻¹ i k) {z : Jet | (pivotMatrix z).det ≠ 0} :=
  rowMap_and_inverse_smooth.2

/-- The coefficient map is smooth on the regular locus in two-jet space. -/
theorem coefficients_smooth_on_regular :
    ContDiffOn ℝ ord coefficients {z : Jet | (pivotMatrix z).det ≠ 0} := by
  let U := {z : Jet | (pivotMatrix z).det ≠ 0}
  refine contDiffOn_pi.mpr fun l => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  let v := Fin.append (0 : E) (fun k => basisTensor i j (sliceI k) (sliceJ k))
  change ContDiffOn ℝ ord (fun z => (∑ k, rowMap z l k * v k) - basisTensor i j l 3) U
  exact (ContDiffOn.sum (fun k _ =>
    (contDiffOn_pi.mp (contDiffOn_pi.mp rowMap_smooth l) k).mul contDiffOn_const)).sub contDiffOn_const

theorem jet_smooth {U : Set E} (op : IsOpen U) {F : E → W} (hF : ContDiffOn ℝ ord F U) :
    ContDiffOn ℝ ord (jet F) U := by
  have first (i : Fin 4) : ContDiffOn ℝ ord (directional F i) U :=
    DirectionalJetWords.dir_smooth op hF _
  exact (contDiffOn_pi.mpr first).prodMk (contDiffOn_pi.mpr fun i =>
    contDiffOn_pi.mpr fun j => DirectionalJetWords.dir_smooth op (first i) _)

private theorem central_jet_regular {O F a} (h : Reference O F a) {ξ : X} (hn : ξ ≠ 0) :
    gradient (coefficients (jet (inChart F) 0),ξ) ≠ 0 := by
  rw [coefficients_jet]
  obtain ⟨d,hd,detEq⟩ := reference_determinant h
  exact regular_of_equivalent_determinant (principalCoefficient (inChart F) 0)
    (frequencyEquiv FourDimSeed.frame FourDimSeed.frame_det_ne).symm hd detEq hn

private theorem stable_jet (z : Jet) (hp : (pivotMatrix z).det ≠ 0)
    {K : Set X} (hc : IsCompact K) (hn : K.Nonempty) (reg : ∀ ξ ∈ K, gradient (coefficients z,ξ) ≠ 0) :
    ∃ s δ : ℝ, 0 < s ∧ 0 < δ ∧ ∀ w ∈ Metric.ball z s,
      |(pivotMatrix z).det| / 2 < |(pivotMatrix w).det| ∧ ∀ ξ ∈ K, δ < ‖gradient (coefficients w,ξ)‖ := by
  obtain ⟨δ,hδ,uniform⟩ := nearby_regular_pencils _ hc hn reg
  obtain ⟨U,uo,center,chart⟩ := PivotRegularity.uniform_chart (pivotMatrix z)
    (isUnit_iff_ne_zero.mpr hp)
  have stable := (pivotMatrix_continuous.continuousAt.tendsto.eventually (uo.mem_nhds center)).and
    ((coefficients_continuousAt hp).tendsto.eventually uniform)
  obtain ⟨s,hs,inside⟩ := Metric.mem_nhds_iff.mp stable
  exact ⟨s,δ,hs,hδ,fun w hw => ⟨chart _ (inside hw).1,(inside hw).2⟩⟩

theorem spatial_ball {Z : Type*} [PseudoMetricSpace Z] {J : E → Z} {U : Set E} (jc : ContinuousAt J 0)
    (hU : U ∈ 𝓝 (0:E)) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0:E) r ⊆ U ∧
      ∀ x ∈ Metric.ball (0:E) r, ∀ w : Z, dist w (J x) < s/2 → w ∈ Metric.ball (J 0) s := by
  have inDomain : ∀ᶠ x in 𝓝 (0:E), x ∈ U := hU
  have near := inDomain.and (jc.tendsto.eventually (Metric.ball_mem_nhds (J 0) (half_pos hs)))
  obtain ⟨r,hr,onBall⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r,hr,fun x hx => (onBall hx).1,?_⟩
  intro x hx w close
  have atRef := Metric.mem_ball.mp (onBall hx).2
  exact Metric.mem_ball.mpr ((dist_triangle w (J x) (J 0)).trans_lt (by linarith only [close, atRef]))

private theorem restrict_to_background (A : E → W) {U : Set E} (hU : U ∈ 𝓝 (0:E))
    (continuousJet : ContinuousAt (jet A) 0) {K : Set X} (hc : IsCompact K) (hn : K.Nonempty)
    (pivotOK : (pivotMatrix (jet A 0)).det ≠ 0)
    (reg : ∀ ξ ∈ K, gradient (coefficients (jet A 0),ξ) ≠ 0) :
    ∃ r ε δ : ℝ, 0 < r ∧ 0 < ε ∧ 0 < δ ∧ Metric.ball (0:E) r ⊆ U ∧
      ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → dist (jet G x) (jet A x) < ε →
        |(pivot A 0).det| / 2 < |(pivot G x).det| ∧
          ∀ ξ ∈ K, δ < ‖gradient (principalCoefficient G x,ξ)‖ := by
  obtain ⟨s,δ,hs,hδ,stable⟩ := stable_jet (jet A 0) pivotOK hc hn reg
  obtain ⟨r,hr,sub,near⟩ := spatial_ball continuousJet hU hs
  refine ⟨r,s/2,δ,hr,half_pos hs,hδ,sub,?_⟩
  intro G x hx close
  have b := stable (jet G x) (near x hx (jet G x) close)
  rw [pivotMatrix_jet,pivotMatrix_jet,coefficients_jet] at b
  exact b

private theorem ref_jet_cont {O F a} (h : Reference O F a) : ContinuousAt (jet (inChart F)) 0 := by
  have ho := h.isOpen.preimage splitChart.continuous
  have hz : (0:E) ∈ splitChart ⁻¹' O := by simpa using h.center
  have hs : ContDiffOn ℝ ord (inChart F) (splitChart ⁻¹' O) := (inChart_analytic h).contDiffOn_of_completeSpace
  exact (jet_smooth ho hs).continuousOn.continuousAt (ho.mem_nhds hz)

/-- One spatial ball, one tolerance on the first and second derivatives, and one
frequency bound work for every background satisfying that tolerance. The constants
are chosen before the background. The pivot is quantitatively bounded away from zero. -/
theorem fixed_ball_of_reference {O F a} (h : Reference O F a)
    {K : Set X} (hc : IsCompact K) (hn : K.Nonempty) (hz : 0 ∉ K) :
    ∃ r ε δ : ℝ, 0 < r ∧ 0 < ε ∧ 0 < δ ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r →
        dist (jet G x) (jet (inChart F) x) < ε →
        |(pivot (inChart F) 0).det| / 2 < |(pivot G x).det| ∧
          ∀ ξ ∈ K, δ < ‖gradient (principalCoefficient G x, ξ)‖ := by
  apply restrict_to_background (inChart F) _ (ref_jet_cont h) hc hn
  · rw [pivotMatrix_jet]
    exact central_pivot h
  · exact fun ξ hξ => central_jet_regular h (fun e => hz (e ▸ hξ))
  · exact (h.isOpen.preimage splitChart.continuous).mem_nhds (by simpa using h.center)

/-- A prescribed coefficient neighborhood pulls back to one spatial ball and one
two-jet tolerance shared by the entire family of perturbations. -/
theorem coefficients_on_fixed_ball {O F a} (h : Reference O F a) {V : Set Coeff}
    (hv : V ∈ 𝓝 (principalCoefficient (inChart F) 0)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → dist (jet G x) (jet (inChart F) x) < ε →
        principalCoefficient G x ∈ V := by
  have reg : (pivotMatrix (jet (inChart F) 0)).det ≠ 0 := by rw [pivotMatrix_jet]; exact central_pivot h
  have pv : V ∈ 𝓝 (coefficients (jet (inChart F) 0)) := by rwa [coefficients_jet]
  obtain ⟨s,hs,near⟩ := Metric.mem_nhds_iff.mp ((coefficients_continuousAt reg).tendsto pv)
  have ho := h.isOpen.preimage splitChart.continuous
  have h₀ : (0 : E) ∈ splitChart ⁻¹' O := by simpa using h.center
  obtain ⟨r,hr,sub,sp⟩ := spatial_ball (ref_jet_cont h) (ho.mem_nhds h₀) hs
  refine ⟨r,s/2,hr,half_pos hs,sub,?_⟩
  intro G x hx close
  rw [← coefficients_jet]
  exact near (sp x hx (jet G x) close)

end
end Conformal49.ReferenceNeighborhood
