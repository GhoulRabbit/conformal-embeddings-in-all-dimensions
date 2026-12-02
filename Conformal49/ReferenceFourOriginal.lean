import Conformal49.ReferenceFourModel

/-! Remove the cubic shear. The analytic map and positive conformal
factor now realize the Euclidean metric on one neighborhood, with all
ten second derivatives of the paper's prescribed frame. -/
namespace Conformal49.ReferenceFourOriginal
noncomputable section
open Set Filter LongGram LongThreeCartesian
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open CKNormalForm (I A time spatial)
open CKFirstOrder (axis)
open ReferenceFourCubic (chosen cart)
open ReferenceFourMixed (g normal)
open ReferenceFourCenterData (tangent)
open ReferenceFourMetric (xyz clock scale height vertical hor metric)
open ReferenceFourGerm (Model)
open Schlafli.DirectionalJetWords (dir)
open LongCubic (cubic Symmetric)
open scoped ContDiff Topology

def Φ := LongShear.chart (-cart)
def radial (p : Domain) := ReferenceSliceMetric.base (xyz p)+(3/4:ℝ)*(clock p*clock p)
def slope (i : I) (p : Domain) := LongShear.slope cart (axis i).1 p
def unit (i : I) : ℝ := if i=Fin.last 3 then 1 else 0

private theorem minus_sym : Symmetric (-cart) :=
  ⟨fun a b c => by simp [ReferenceFourCubic.cart_sym.first a b c],
   fun a b c => by simp [ReferenceFourCubic.cart_sym.last a b c]⟩
private theorem zero : Φ 0 = 0 := LongShear.origin _
private theorem radial_zero : radial 0 = 1 := by simp [radial,ReferenceSliceMetric.base]
private theorem transform_scale (p : Domain) : scale chosen (Φ p) = radial p := by
  have neg (x : X) : cubic (-cart) x = -cubic cart x := by simp [cubic,neg_div]
  change ReferenceSliceMetric.base (toZ p.1) + (3/4:ℝ) *
    ((p.2-cubic (-cart) p.1-cubic chosen (toZ p.1))*(p.2-cubic (-cart) p.1-cubic chosen (toZ p.1))) = _
  rw [neg,ReferenceFourCubic.cubic_cart]
  unfold radial
  change _ = ReferenceSliceMetric.base (toZ p.1)+(3/4:ℝ)*(p.2*p.2)
  ring

private theorem radialA (p : Domain) : AnalyticAt ℝ radial p := by
  let Q := ReferenceSliceMetric.quad
  have d : AnalyticAt ℝ (fun z : Domain => Q (xyz z) (xyz z)) p :=
    (((Q.analyticAt _).comp (xyz.analyticAt p)).contDiffAt.clm_apply (xyz.analyticAt p).contDiffAt).analyticAt
  exact (analyticAt_const.add (analyticAt_const.mul d)).add (analyticAt_const.mul ((clock.analyticAt p).mul (clock.analyticAt p)))

private theorem vertical_value (i : I) (p : Domain) : vertical chosen i (Φ p) = unit i - slope i p := by
  induction i using Fin.lastCases with
  | last =>
    change vertical chosen (Fin.last 3) (Φ p) = unit (Fin.last 3) - LongShear.slope cart (axis time).1 p
    simp only [vertical,Fin.lastCases_last,unit,if_pos rfl,ReferenceFourRows.axes_t]
    simp [LongShear.slope,timeAxis,dir]
  | cast a =>
    change vertical chosen a.castSucc (Φ p) = unit a.castSucc - LongShear.slope cart (axis (spatial a)).1 p
    simp only [vertical,Fin.lastCases_castSucc,unit,if_neg (Fin.castSucc_ne_last a),ReferenceFourRows.axes_sp,zero_sub]
    exact congrArg Neg.neg (ReferenceFourCubic.slope_cart a p.1)

private theorem horizontal_identity (i j : I) : hor i j + unit i * unit j = if i=j then 1 else 0 := by
  by_cases eq : i=j <;> by_cases hi : i=Fin.last 3 <;> by_cases hj : j=Fin.last 3 <;>
    simp_all [hor,unit]

private theorem chain {O G u} (M : Model O G u) (i : I) (p : Domain) (hp : Φ p∈O) :
    dir (axis i) (G ∘ Φ) p = dir (axis i) G (Φ p) + slope i p • dir timeAxis G (Φ p) := by
  have h := LongSurfaceCoordinates.chain (-cart) (M.map_analytic _ hp) (axis i)
  have n : LongShear.slope (-cart) (axis i).1 p = -(slope i p) := by
    simp [LongShear.slope,ReferenceFourOriginal.slope,LongCubic.first (-cart) minus_sym,LongCubic.first cart ReferenceFourCubic.cart_sym,neg_div]
  rw [n,neg_smul,sub_neg_eq_add] at h
  exact h

private theorem orthonormal {O G u} (M : Model O G u) (i j : I) (p : Domain) (hp : Φ p∈O) :
    dir (axis i) (G ∘ Φ) p ⬝ᵥ dir (axis j) (G ∘ Φ) p =
      (Real.exp (2*u (Φ p)) * radial p) * (if i=j then 1 else 0) := by
  have met (a b : I) := M.metric (Φ p) hp a b
  have horL (a : I) : hor time a = 0 := by simp [hor,time,show (Fin.last 3)=3 from rfl]
  have horR (a : I) : hor a time = 0 := by by_cases h : a=time <;> simp_all [hor,time,show (Fin.last 3)=3 from rfl]
  have zu : unit time = 1 := if_pos rfl
  have zs : slope time p = 0 := by simp only [ReferenceFourOriginal.slope,ReferenceFourRows.axes_t]; simp [LongShear.slope,timeAxis,dir]
  have m (a b : I) : dir (axis a) G (Φ p) ⬝ᵥ dir (axis b) G (Φ p) =
      Real.exp (2*u (Φ p))*radial p*(hor a b + (unit a - slope a p)*(unit b - slope b p)) := by
    rw [met]
    change _ * (scale chosen (Φ p)*(hor a b + vertical chosen a (Φ p) * vertical chosen b (Φ p))) = _
    rw [transform_scale,vertical_value,vertical_value]
    unfold ScaledMetricJets.scale
    ring
  rw [chain M i p hp,chain M j p hp,← ReferenceFourRows.axes_t]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,m,horL,horR,zu,zs]
  rw [← horizontal_identity]
  ring

def components (p : Domain) : Vec 4 := Fin.lastCases p.2 p.1
private theorem expand (p : Domain) : ∑ i, components p i • axis i = p := by
  rw [Fin.sum_univ_castSucc]
  simp only [components,Fin.lastCases_castSucc,Fin.lastCases_last,show axis (Fin.last 3) = timeAxis from ReferenceFourRows.axes_t,
    show ∀ i : A, axis i.castSucc = spaceAxis i from ReferenceFourRows.axes_sp]
  ext k
  · fin_cases k <;> simp [Fin.sum_univ_three,timeAxis,spaceAxis,Pi.single_apply]
  · simp [Fin.sum_univ_three,timeAxis,spaceAxis]

private theorem injective {G : Domain → Vec 9}
    (h : ∀ i j, dir (axis i) G 0 ⬝ᵥ dir (axis j) G 0 = (if i=j then 1 else 0)) :
    Function.Injective (fderiv ℝ G 0) := by
  let D := fderiv ℝ G 0
  have sum_pair (v : I → Vec 9) (w : Vec 9) : (∑ j, v j) ⬝ᵥ w = ∑ j, v j ⬝ᵥ w := by
    simp only [dotProduct,Finset.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  have test (p : Domain) (i : I) : D p ⬝ᵥ D (axis i) = components p i := by
    calc
      _ = (D (∑ j, components p j • axis j)) ⬝ᵥ D (axis i) := by rw [expand]
      _ = _ := by
        simp only [map_sum,map_smul,sum_pair,smul_dotProduct,smul_eq_mul]
        change (∑ j, components p j * (dir (axis j) G 0 ⬝ᵥ dir (axis i) G 0)) = _
        simp [h,mul_ite]
  intro x y eq
  have c (i : I) : components x i = components y i := (test x i).symm.trans ((congrArg (· ⬝ᵥ D (axis i)) eq).trans (test y i))
  rw [← expand x,← expand y]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • axis i) (c i)

structure Reference (O : Set Domain) (F : Domain → Vec 9) (a : Domain → ℝ) : Prop where
  isOpen : IsOpen O
  center : 0∈O
  map_analytic : AnalyticOnNhd ℝ F O
  factor_analytic : AnalyticOnNhd ℝ a O
  embedding : Topology.IsEmbedding (fun x : O => F x.val)
  positive : ∀ p∈O, 0<a p
  metric : ∀ p∈O, ∀ i j, a p*(dir (axis i) F p ⬝ᵥ dir (axis j) F p) = (if i=j then 1 else 0)
  value : F 0 = 0
  first : ∀ i, dir (axis i) F 0 = tangent i
  second : ∀ i j, dir (axis i) (dir (axis j) F) 0 = normal (ReferenceFrame.transformed i j)

theorem undo {O G u} (M : Model O G u) : ∃ W F a, Reference W F a := by
  let F := G ∘ Φ
  let q := fun p => Real.exp (2*u (Φ p))*radial p
  let V := Φ ⁻¹' O ∩ {p | 0 < radial p}
  have phiA (p : Domain) : AnalyticAt ℝ Φ p := LongShear.chartA _ p
  have ov : IsOpen V := (M.isOpen.preimage (continuous_iff_continuousAt.mpr fun p => (phiA p).continuousAt)).inter
    (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun p => (radialA p).continuousAt))
  have vz : (0:Domain)∈V := ⟨show Φ 0∈O from zero.symm ▸ M.center,
    show (0:ℝ)<radial 0 from by rw [radial_zero]; exact zero_lt_one⟩
  have fa (p) (hp : p∈V) : AnalyticAt ℝ F p := (M.map_analytic _ hp.1).comp (phiA p)
  have qa (p) (hp : p∈V) : AnalyticAt ℝ q p :=
    (analyticAt_rexp.comp (analyticAt_const.mul ((M.scalar_analytic _ hp.1).comp (phiA p)))).mul (radialA p)
  have qp (p) (hp : p∈V) : 0<q p := mul_pos (Real.exp_pos _) hp.2
  have d₀ (i j) : dir (axis i) F 0 ⬝ᵥ dir (axis j) F 0 = (if i=j then 1 else 0) := by
    simpa only [zero,M.scalar_zero,radial_zero,mul_zero,Real.exp_zero,mul_one,one_mul] using orthonormal M i j 0 vz.1
  obtain ⟨W,sub,ow,w₀,embed⟩ := Schlafli.FourConformalLocal.embedding_near ov vz
    (fun p hp => (fa p hp).contDiffAt.contDiffWithinAt) (injective d₀)
  refine ⟨W,F,fun p => (q p)⁻¹,ow,w₀,fun p hp => fa p (sub hp),fun p hp => (qa p (sub hp)).fun_inv (qp p (sub hp)).ne',
    embed,fun p hp => inv_pos.mpr (qp p (sub hp)),?_,(congrArg G zero).trans M.value,?_,?_⟩
  · intro p hp i j
    rw [show dir (axis i) F p ⬝ᵥ dir (axis j) F p = q p*(if i=j then 1 else 0) from orthonormal M i j p (sub hp).1,
      inv_mul_cancel_left₀ (qp p (sub hp)).ne']
  · intro i
    exact (LongSurfaceCoordinates.first0 (-cart) minus_sym (M.map_analytic 0 M.center) _).trans (M.first i)
  · intro i j
    exact (LongSurfaceCoordinates.second0 (-cart) minus_sym (M.map_analytic 0 M.center) _ _).trans (M.second i j)


end
end Conformal49.ReferenceFourOriginal
