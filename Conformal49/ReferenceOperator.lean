import Conformal49.Reference49
import Conformal49.ReferenceCharacteristics

/-! Put the constructed reference immersion into the domain and target conventions of
the moving PDE, then read its tangent and normal rows in those coordinates. -/
namespace Conformal49.ReferenceOperator
open Matrix Set Filter
open Schlafli.FourDimReconstruction
open Schlafli.DirectionalJetWords (dir)
open LongGram (Vec)
open AnalyticMetricConstraints (Domain)
open ReferenceFourCenterData (tangent)
open ReferenceFourMixed (normal)
open ReferenceFourOriginal (Reference)
open scoped InnerProductSpace Topology
noncomputable section

def splitChart : E →L[ℝ] Domain :=
  (ContinuousLinearMap.pi fun i : Fin 3 =>
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) i.castSucc).prod
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) (Fin.last 3))

private theorem split_axis (i : Fin 4) : splitChart (axis i) = CKFirstOrder.axis i := by
  induction i using Fin.lastCases with
  | last =>
    rw [CKFirstOrder.axis, Fin.lastCases_last]
    apply Prod.ext
    · funext j
      change (Pi.single (Fin.last 3) 1 : E) j.castSucc = 0
      simp [Pi.single_apply]
      exact Fin.castSucc_ne_last j
    · change (Pi.single (Fin.last 3) 1 : E) (Fin.last 3) = 1
      simp
  | cast i =>
    rw [CKFirstOrder.axis, Fin.lastCases_castSucc]
    apply Prod.ext
    · funext j
      change (Pi.single i.castSucc 1 : E) j.castSucc = (Pi.single i 1 : Vec 3) j
      simp [Pi.single_apply]
    · change (Pi.single i.castSucc 1 : E) (Fin.last 3) = 0
      simp [Pi.single_apply]
      exact Ne.symm (Fin.castSucc_ne_last i)

abbrev targetMap : Vec 9 →L[ℝ] W := (EuclideanSpace.equiv (Fin 9) ℝ).symm.toContinuousLinearMap
def inChart (F : Domain → Vec 9) (x : E) : W := targetMap (F (splitChart x))

private theorem inner_target (u v : Vec 9) : ⟪targetMap u, targetMap v⟫_ℝ = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm v u

theorem inChart_analytic {O F a} (h : Reference O F a) :
    AnalyticOnNhd ℝ (inChart F) (splitChart ⁻¹' O) := by
  intro x hx
  exact (targetMap.analyticAt _).comp ((h.map_analytic _ hx).comp (splitChart.analyticAt _))

private theorem first_chain {F : Domain → Vec 9} {x : E} (hf : AnalyticAt ℝ F (splitChart x)) (i : Fin 4) :
    directional (inChart F) i x = inChart (dir (CKFirstOrder.axis i) F) x := by
  change fderiv ℝ (targetMap ∘ (F ∘ splitChart)) x (axis i) = _
  rw [fderiv_comp x targetMap.differentiableAt (hf.differentiableAt.comp x splitChart.differentiableAt),
    fderiv_comp x hf.differentiableAt splitChart.differentiableAt, targetMap.fderiv, splitChart.fderiv]
  simp only [ContinuousLinearMap.comp_apply, split_axis, inChart, dir]

theorem metric_on_chart {O F a} (h : Reference O F a) {x : E} (hx : splitChart x ∈ O) (i j : Fin 4) :
    a (splitChart x)*⟪directional (inChart F) i x,directional (inChart F) j x⟫_ℝ =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [first_chain (h.map_analytic _ hx) i,first_chain (h.map_analytic _ hx) j]
  simpa only [inChart,inner_target,Matrix.one_apply] using h.metric (splitChart x) hx i j

theorem central_first {O F a} (h : Reference O F a) (i : Fin 4) :
    directional (inChart F) i 0 = targetMap (tangent i) := by
  rw [first_chain (by simpa using h.map_analytic 0 h.center : AnalyticAt ℝ F (splitChart 0)),
    inChart, map_zero, h.first]

theorem central_second {O F a} (h : Reference O F a) (i j : Fin 4) :
    directional (directional (inChart F) i) j 0 = targetMap (normal (ReferenceFrame.transformed i j)) := by
  have nh : splitChart ⁻¹' O ∈ 𝓝 (0 : E) := (h.isOpen.preimage splitChart.continuous).mem_nhds
    (by simpa using h.center)
  have eqn : directional (inChart F) i =ᶠ[𝓝 0] inChart (dir (CKFirstOrder.axis i) F) := by
    filter_upwards [nh] with x hx using first_chain (h.map_analytic _ hx) i
  have h₂ := first_chain (F := dir (CKFirstOrder.axis i) F) (x := 0)
    (by simpa using LongSurfaceCK.dirA (h.map_analytic 0 h.center) (CKFirstOrder.axis i)) j
  change (fderiv ℝ _ 0) (axis j) = _
  rw [eqn.fderiv_eq]
  exact h₂.trans (by rw [inChart, map_zero, h.second, ReferenceFrame.transformed_sym j i])

theorem tangent_test (i : Fin 4) (v : Vec 9) : tangent i ⬝ᵥ v = v (Fin.natAdd 5 i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [tangent, Fin.lastCases_last]
    change LongSurfaceRealization.append 8 (0,1) ⬝ᵥ v = _
    simp [ReferenceSliceMatrix.append_pair]
  | cast i =>
    rw [tangent, Fin.lastCases_castSucc]
    simp only [ReferenceFourTraces.inPlane, ReferenceSliceMatrix.append_pair, zero_mul, add_zero]
    obtain ⟨h₀,h₁,h₂⟩ := ReferenceSliceMatrix.tangent_values (ReferenceSliceMatrix.head v)
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

private theorem tangent_single (i : Fin 4) : tangent i = Pi.single (Fin.natAdd 5 i) 1 := by
  funext k
  have h := tangent_test i (Pi.single k 1)
  simpa [dotProduct_single, Pi.single_apply, eq_comm] using h

theorem normal_test (b : Vec 5) (v : Vec 9) :
    normal b ⬝ᵥ v = b ⬝ᵥ (fun k : Fin 5 => v (k.castAdd 4)) := by
  change LongSurfaceRealization.append 8 (_,0) ⬝ᵥ v = _
  rw [ReferenceSliceMatrix.append_pair, zero_mul, add_zero, ReferenceSliceMatrix.normal_pair,
    dotProduct_comm _ b]
  rfl

theorem central_metric {O F a} (h : Reference O F a) (i j : Fin 4) :
    ⟪directional (inChart F) i 0, directional (inChart F) j 0⟫_ℝ =
      (if i = j then 1 else 0) := by
  rw [central_first h, central_first h, inner_target, tangent_test, tangent_single]
  have same : Fin.natAdd 5 i = Fin.natAdd 5 j ↔ i = j := by
    constructor
    · intro he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    · rintro rfl
      rfl
  simp [Pi.single_apply, same, eq_comm]

private theorem tangent_normal (i : Fin 4) (b : Vec 5) : tangent i ⬝ᵥ normal b = 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [tangent, Fin.lastCases_last]
    simp [ReferenceFourCenterData.timeVector, normal, ReferenceFourTraces.inPlane,
      LongSurfaceRealization.append_dot]
  | cast j =>
    simp [tangent, normal, ReferenceFourTraces.inPlane, LongSurfaceRealization.append_dot,
      ReferenceFourMixed.perpendicular]

/-- The actual ten-row reconstruction matrix of the reference has no kernel. Its
tangent rows determine four coordinates, and the six slice entries determine the
other five coordinates and the conformal scalar. -/
theorem central_pivot {O F a} (h : Reference O F a) : (pivot (inChart F) 0).det ≠ 0 := by
  intro sing
  obtain ⟨u,hu,zeroRows⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  let v : Vec 9 := fun k => u k.castSucc
  let c : Vec 5 := fun k => v (k.castAdd 4)
  let b := u (Fin.last 9)
  have top (i : Fin 4) : v (Fin.natAdd 5 i) = 0 := by
    have e := congrFun zeroRows (i.castAdd 6)
    change (pivot (inChart F) 0 (i.castAdd 6)) ⬝ᵥ u = 0 at e
    rw [pivot, Fin.append_left, row_action, central_first h, zero_mul, add_zero] at e
    change ⟪targetMap (tangent i), targetMap v⟫_ℝ = 0 at e
    simpa only [inner_target, tangent_test] using e
  have lower (s : Fin 6) : c ⬝ᵥ ReferenceFrame.transformed (sliceI s) (sliceJ s) +
      b * (if sliceI s = sliceJ s then 1 else 0) = 0 := by
    have e := congrFun zeroRows (Fin.natAdd 4 s)
    change (pivot (inChart F) 0 (Fin.natAdd 4 s)) ⬝ᵥ u = 0 at e
    rw [pivot, Fin.append_right, secondRow, row_action, central_metric h, central_second h] at e
    change ⟪targetMap (normal _), targetMap v⟫_ℝ + _ * b = 0 at e
    rw [inner_target, normal_test, dotProduct_comm, mul_comm _ b] at e
    exact e
  have slice (i j : Fin 3) : c ⬝ᵥ ReferenceFrame.transformed i.castSucc j.castSucc +
      b * (1 : ReferenceFrame.Sym3) i j = 0 := by
    have cover : ∃ s, (sliceI s = i.castSucc ∧ sliceJ s = j.castSucc) ∨
        (sliceI s = j.castSucc ∧ sliceJ s = i.castSucc) := by
      fin_cases i <;> fin_cases j <;> decide
    obtain ⟨s, ⟨hi,hj⟩ | ⟨hi,hj⟩⟩ := cover
    · simpa only [hi,hj,Matrix.one_apply,Fin.castSucc_inj] using lower s
    · rw [ReferenceFrame.transformed_sym i.castSucc j.castSucc]
      simpa only [hi,hj,Matrix.one_apply,Fin.castSucc_inj,eq_comm] using lower s
  have allZero := ReferenceFrame.slice_separates c b slice
  apply hu
  funext k
  induction k using Fin.lastCases with
  | last => exact congrArg Prod.snd allZero
  | cast k =>
    refine Fin.addCases (m:=5) (n:=4) (fun i => ?_) (fun i => ?_) k
    · exact congrFun (congrArg Prod.fst allZero) i
    · exact top i

/-- The analytic reference jets establish the six orthogonality conditions needed
to identify the determinant of the differential operator, in its actual equation frame. -/
theorem reference_determinant {O F a} (h : Reference O F a) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ ξ, Schlafli.FourSymbolStability.polynomial
        (principalCoefficient (inChart F) 0, ξ) =
      d * Schlafli.FourSymbolStability.polynomial (Schlafli.FourSymbolStability.base,
        (Schlafli.FourSymbolStability.frequencyEquiv Schlafli.FourDimSeed.frame
          Schlafli.FourDimSeed.frame_det_ne).symm ξ) := by
  have ho := h.isOpen.preimage splitChart.continuous
  have hz : (0 : E) ∈ splitChart ⁻¹' O := by simpa using h.center
  have hs : ContDiffOn ℝ ord (inChart F) (splitChart ⁻¹' O) :=
    (inChart_analytic h).contDiffOn_of_completeSpace
  have geo := principal_pair_geometry ho hs hz (central_pivot h)
  apply ReferenceCharacteristics.determinant_from_normal_forms _ _ Schlafli.FourDimSeed.frame_det_ne
    (principalCoefficient_symm (inChart F) 0) _ _
    (ReferenceCharacteristics.transverse_determinant_ne_zero (inChart F) 0)
  · intro l n
    let nb : Vec 5 := Pi.single n 1
    have perp (i : Fin 4) : ⟪directional (inChart F) i 0, targetMap (normal nb)⟫_ℝ = 0 := by
      rw [central_first h, inner_target, tangent_normal]
    have component (i j : Fin 4) :
        ⟪directional (directional (inChart F) i) j 0, targetMap (normal nb)⟫_ℝ =
        (Schlafli.FourDimSeed.frame.transpose * Schlafli.RealGauss.B n * Schlafli.FourDimSeed.frame) i j := by
      rw [central_second h, inner_target, ReferenceFourMixed.norm_dot, ReferenceFrame.congr_entry]
      simp [nb, ReferenceFrame.transformed, ReferenceFrame.normal, dotProduct_single]
    simpa only [Schlafli.CommonKernel.pair, component, mul_comm] using
      (geo l).2 (targetMap (normal nb)) perp
  · intro l
    rw [Schlafli.FourDimSeed.frame_gram]
    simpa only [Schlafli.CommonKernel.pair, central_metric h, Matrix.one_apply, mul_comm] using (geo l).1

end
end Conformal49.ReferenceOperator
