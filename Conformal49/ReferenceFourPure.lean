import Conformal49.ReferenceFourModel
import Conformal49.ReferenceFourInduced

/-! Determine the remaining transverse acceleration and the pure time
derivative of the conformal factor by uniqueness in the slice matrix. -/
namespace Conformal49.ReferenceFourPure
noncomputable section
open Set LongGram LongThreeCartesian
open AnalyticMetricConstraints (Domain spaceAxis timeAxis)
open CKNormalForm (I A time spatial)
open CKFirstOrder (Fields axis tangentialMetric)
open ReferenceFourRows (one two Eqn scaled christ secondValue)
open ReferenceFourMixed (g normal)
open ReferenceFourCubic (chosen pure cross)
open ReferenceFourCenterData (JetData tangent timeVector)
open ReferenceFourTraces (position inPlane)
open ReferenceFourEvolution (Data)
open ReferenceSliceMatrix (fields upper lower head shape)
open LongThreeSurfaceData (normal3)
open LongSurfaceRealization (append append_dot)
open Schlafli.FourDimAnalyticSlice (sliceMatrix Nine)
open Schlafli.DirectionalJetWords (dir)
open scoped ContDiff Topology
set_option maxRecDepth 6500

private theorem rate {Ω : Set Domain} (op : IsOpen Ω) {u : Fields} (hz : (0:Domain)∈Ω)
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω)
    (C : JetData u) (a b : A) :
    dir timeAxis (christ g u a b) 0 - dir (spaceAxis a) (dir (spaceAxis b) (scaled g u time time)) 0 / 2 =
    (-3/2:ℝ)*(if a=b then 1 else 0) - (if a=b then 1 else 0)*dir timeAxis (dir timeAxis (u 9)) 0 := by
  have first_s (i : A) : dir (spaceAxis i) (u 9) 0 = 0 := by simpa only [ReferenceFourRows.axes_sp] using C.log_first (spatial i)
  have first_t : dir timeAxis (u 9) 0 = 0 := by simpa only [ReferenceFourRows.axes_t] using C.log_first time
  have dd (i j : I) (p q : Domain) := ScaledMetricJets.second op (ua 9).contDiffOn_of_completeSpace
    (ga i j).contDiffOn_of_completeSpace p q hz
  rw [ReferenceFourRows.christ_rate a b (fun i j => ga i j 0 hz) (ua 9 0 hz)]
  simp only [scaled,dd,ScaledMetricJets.scale,C.log_zero,mul_zero,Real.exp_zero,one_mul,first_s,first_t,zero_mul,
    zero_add,C.log_space,ReferenceFourMixed.value]
  have ns (i : A) : time≠spatial i := Ne.symm (Fin.castSucc_ne_last i)
  simp only [if_neg (ns _),mul_zero,add_zero,if_pos rfl,if_true,mul_one]
  change (dir timeAxis (dir (spaceAxis a) (g time (spatial b))) 0 +
    dir timeAxis (dir (spaceAxis b) (g time (spatial a))) 0 -
    (dir timeAxis (dir timeAxis (g (spatial a) (spatial b))) 0 +
     2 * dir timeAxis (dir timeAxis (u 9)) 0 * (if spatial a=spatial b then 1 else 0)))/2 -
    dir (spaceAxis a) (dir (spaceAxis b) (g time time)) 0 / 2 = _
  rw [show dir timeAxis (dir (spaceAxis a) (g time (spatial b))) 0 = 0 from ReferenceFourCubic.mixed_time_second a b,
    show dir timeAxis (dir (spaceAxis b) (g time (spatial a))) 0 = 0 from ReferenceFourCubic.mixed_time_second b a,
    show dir timeAxis (dir timeAxis (g (spatial a) (spatial b))) 0 = _ from ReferenceFourCubic.space_time_second a b,
    show dir (spaceAxis a) (dir (spaceAxis b) (g time time)) 0 = _ from ReferenceFourCubic.time_space_second a b]
  simp only [spatial,Fin.castSucc_inj]
  ring

private theorem head_pair (w : Vec 8) (v : Vec 9) : inPlane w ⬝ᵥ v = w ⬝ᵥ head v := by
  change (append 8 (w,0)) ⬝ᵥ v = _
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [LongSurfaceRealization.append_cast,LongSurfaceRealization.append_last,zero_mul,add_zero]
  rfl

private theorem time_pair (v : Vec 9) : timeVector ⬝ᵥ v = v (Fin.last 8) := by
  change append 8 (0,1) ⬝ᵥ v = _
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [LongSurfaceRealization.append_cast,LongSurfaceRealization.append_last,Pi.zero_apply,zero_mul,one_mul,
    Finset.sum_const_zero,zero_add]

theorem pure_jet {Ω : Set Domain} (op : IsOpen Ω) {u : Fields} (hz : (0:Domain)∈Ω)
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω)
    {V : Set X} {F : X → Vec 8} {v : X → Nine} {r} (D : Data g F v r V)
    (C : JetData u) (eqn : Eqn g u 0) :
    two u time time 0 = normal pure ∧ dir timeAxis (dir timeAxis (u 9)) 0 = 0 := by
  let mat := sliceMatrix (fields F) (tangentialMetric g) 0
  let vtt := two u time time 0
  let logtt := dir timeAxis (dir timeAxis (u 9)) 0
  let w := append 8 (head vtt,logtt)
  have H := D.1
  have fa := H.2.2.1 0 H.2.1
  have sd (i j k : I) : dir (axis k) (scaled g u i j) 0 = 0 := by
    rw [scaled,ScaledMetricJets.first op (ua 9).contDiffOn_of_completeSpace (ga i j).contDiffOn_of_completeSpace _ hz]
    simp [dir,ReferenceFourMixed.first_zero,show fderiv ℝ (u 9) 0 (axis k) = 0 from C.log_first k]
  have first (i : I) : tangent i ⬝ᵥ vtt = 0 := by
    have eq := ReferenceFourRows.first_pairing op ua ga hz eqn i
    rw [← ReferenceFourRows.axes_t,sd,sd,C.tangent_first] at eq
    simpa only [zero_div,sub_zero] using eq
  have l : vtt (Fin.last 8) = 0 := (time_pair vtt).symm.trans
    (by simpa only [tangent,show time=Fin.last 3 from rfl,Fin.lastCases_last] using first time)
  have first_sp (i : A) : targetAxis 5 i ⬝ᵥ head vtt = 0 := by
    have eq : inPlane (targetAxis 5 i) ⬝ᵥ vtt = 0 := by
      simpa only [tangent,spatial,Fin.lastCases_castSucc] using first (spatial i)
    rwa [head_pair] at eq
  have second (i j : A) : normal3 (shape i j) ⬝ᵥ head vtt + (if i=j then 1 else 0)*logtt = shape i j ⬝ᵥ pure := by
    have eq := ReferenceFourRows.second_pairing op (ReferenceFourMetric.symmetric chosen) ua ga hz eqn i j
    change two u (spatial i) (spatial j) 0 ⬝ᵥ vtt =
      two u (spatial i) time 0 ⬝ᵥ two u (spatial j) time 0 + _ - _ / 2 at eq
    rw [C.space_second,C.mixed_second,C.mixed_second,ReferenceFourMixed.norm_dot] at eq
    change inPlane (normal3 (shape i j)) ⬝ᵥ vtt = _ at eq
    rw [head_pair] at eq
    change normal3 (shape i j) ⬝ᵥ head vtt = cross i ⬝ᵥ cross j +
      dir timeAxis (christ g u i j) 0 - dir (spaceAxis i) (dir (spaceAxis j) (scaled g u time time)) 0 / 2 at eq
    have K := rate op hz ua ga C i j
    dsimp only [logtt]
    linarith only [eq,K,ReferenceFourCubic.last_gauss i j]
  have headw : head w = head vtt := funext fun i => LongSurfaceRealization.append_cast _ i
  have li : w (Fin.last 8) = logtt := LongSurfaceRealization.append_last _
  have same : mat.mulVec w = mat.mulVec (normal pure) := by
    funext k
    by_cases h : k.val < 3
    · let i : Fin 3 := ⟨k.val,h⟩
      have ke : k=upper i := rfl
      rw [ke]
      change (sliceMatrix _ _ 0).mulVec w _ = (sliceMatrix _ _ 0).mulVec (normal pure) _
      rw [ReferenceFourSliceRows.row_upper _ fa,ReferenceFourSliceRows.row_upper _ fa,H.2.2.2.2.2.2.1,headw,ReferenceFourMixed.head_norm,
        first_sp,ReferenceFourMixed.perpendicular]
    · let s : Fin 6 := ⟨k.val-3,by omega⟩
      have ke : k=lower s := by apply Fin.ext; change k.val=k.val-3+3; omega
      rw [ke]
      change (sliceMatrix _ _ 0).mulVec w _ = (sliceMatrix _ _ 0).mulVec (normal pure) _
      rw [ReferenceFourSliceRows.row_lower _ fa,ReferenceFourSliceRows.row_lower _ fa,H.2.2.2.2.2.2.2,headw,li,
        ReferenceFourMixed.head_norm,ReferenceFourMixed.norm_last,mul_zero,add_zero,LongThreeRealization.normal3_dot]
      have met (a b : A) : tangentialMetric g a b 0 = (if a=b then 1 else 0) := by
        simpa only [spatial,Fin.castSucc_inj] using ReferenceFourMixed.value a.castSucc b.castSucc
      rw [met]
      exact second _ _
  have hd₀ := (D.2.2.2.2 0 H.2.1).1
  have hd : mat.det ≠ 0 := by with_reducible exact hd₀
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det mat).mpr (isUnit_iff_ne_zero.mpr hd))
  have eq := inj same
  refine ⟨?_,li.symm.trans ((congrFun eq (Fin.last 8)).trans (ReferenceFourMixed.norm_last _))⟩
  funext k
  induction k using Fin.lastCases with
  | last => exact l.trans (ReferenceFourMixed.norm_last pure).symm
  | cast k => exact (LongSurfaceRealization.append_cast (head vtt,logtt) k).symm.trans (congrFun eq k.castSucc)

end
end Conformal49.ReferenceFourPure
