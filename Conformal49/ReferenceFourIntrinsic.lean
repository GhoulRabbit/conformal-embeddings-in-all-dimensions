import Conformal49.ReferenceFourMetric

/-! Full central metric two-jet after the cubic shear. Spatial, mixed
and pure fourth derivatives are computed from the same metric function. -/
namespace Conformal49.ReferenceFourIntrinsic
noncomputable section
open Set Filter LongGram LongThreeMetric
open ReferenceFourMetric (metric xyz clock height hor vertical scale)
open LongThreeCartesian (axis3 X)
open LongCubic (Tri Symmetric cubic)
open LongSurfaceCK (dirA)
open Schlafli.DirectionalJetWords (dir)
open AnalyticMetricConstraints (Domain spaceAxis timeAxis)
open LongThreePullback (dadd dmul ddadd)
open scoped Topology ContDiff

section Calculus
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem ddmul {f g : E → ℝ} (fa : AnalyticAt ℝ f 0) (ga : AnalyticAt ℝ g 0) (a b : E) :
    dir a (dir b (f*g)) 0 = dir a (dir b f) 0 * g 0 + dir b f 0 * dir a g 0 +
      (dir a f 0 * dir b g 0 + f 0 * dir a (dir b g) 0) := by
  have eq : dir b (f*g) =ᶠ[𝓝 0] (dir b f)*g + f*dir b g := by
    filter_upwards [fa.eventually_analyticAt,ga.eventually_analyticAt] with p u v using dmul u v b
  change (fderiv ℝ (dir b (f*g)) 0) a = _
  rw [eq.fderiv_eq]
  change dir a ((dir b f)*g + f*dir b g) 0 = _
  rw [dadd ((dirA fa b).mul ga) (fa.mul (dirA ga b)),dmul (dirA fa b) ga,dmul fa (dirA ga b)]

theorem ddlinear (L : E →L[ℝ] Y) {f : Y → ℝ} (fa : AnalyticAt ℝ f 0) (a b : E) :
    dir a (dir b (f ∘ L)) 0 = dir (L a) (dir (L b) f) 0 := by
  have a₀ : AnalyticAt ℝ f (L 0) := by simpa using fa
  have eq : dir b (f ∘ L) =ᶠ[𝓝 0] (dir (L b) f) ∘ L := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually a₀.eventually_analyticAt] with p hp
    exact LongThreeCK.dir_comp_linear L hp.differentiableAt b
  have d := congrArg (fun M : E →L[ℝ] ℝ => M a) eq.fderiv_eq
  exact d.trans (by simpa only [map_zero] using LongThreeCK.dir_comp_linear L (dirA a₀ (L b)).differentiableAt a)

theorem dconstant (v : ℝ) (b : E) : dir b (fun _ : E => v) = 0 := by
  funext x; simp [dir]

end Calculus

def horizontal (i : Fin 4) : Z := Fin.lastCases 0 axis3 i
def unit (i : Fin 4) : ℝ := if i=Fin.last 3 then 1 else 0

private theorem height_first (T : Tri Z) (s : Symmetric T) (a : Domain) :
    dir a (height T) 0 = clock a := by
  have c0 : fderiv ℝ (cubic T) 0 = 0 := by
    apply ContinuousLinearMap.ext; intro b
    change dir b (cubic T) 0 = 0
    rw [LongCubic.first T s]; simp
  have ca := LongCubic.analytic_cubic T (xyz 0)
  have h := (clock.hasFDerivAt (x:=0)).sub (ca.differentiableAt.hasFDerivAt.comp 0 xyz.hasFDerivAt)
  change (fderiv ℝ (fun p : Domain => clock p - cubic T (xyz p)) 0) a = _
  exact (congrArg (fun L : Domain →L[ℝ] ℝ => L a) h.fderiv).trans (by simp [c0])

theorem scale_second (T : Tri Z) (s : Symmetric T) (a b : Domain) :
    dir a (dir b (scale T)) 0 = (3/2:ℝ)*(ReferenceSliceMetric.quad (xyz a) (xyz b)+clock a * clock b) := by
  let f := ReferenceSliceMetric.base ∘ xyz
  let h := height T
  have fa : AnalyticAt ℝ f 0 :=
    (show AnalyticAt ℝ ReferenceSliceMetric.base (xyz 0) by simpa using ReferenceSliceMetric.baseJet.analytic).comp (xyz.analyticAt 0)
  have ha : AnalyticAt ℝ h 0 :=
    (clock.analyticAt 0).sub ((LongCubic.analytic_cubic T (xyz 0)).comp (xyz.analyticAt 0))
  have h₀ : h 0 = 0 := by simp [h,height,cubic]
  let c : Domain → ℝ := fun _ => 3/4
  have ca : AnalyticAt ℝ c 0 := analyticAt_const
  change dir a (dir b (f + c*(h*h))) 0 = _
  rw [ddadd fa (ca.mul (ha.mul ha)),ddmul ca (ha.mul ha),ddmul ha ha]
  rw [show dir b c = 0 from dconstant _ _,show dir a c = 0 from dconstant _ _]
  simp only [Pi.zero_apply,zero_mul,zero_add,Pi.mul_apply,h₀,mul_zero,add_zero,
    show dir a h 0 = clock a from height_first T s a,show dir b h 0 = clock b from height_first T s b]
  dsimp only [f,c]
  rw [ddlinear xyz ReferenceSliceMetric.baseJet.analytic, ReferenceSliceMetric.baseJet.second]
  ring

theorem vertical_second (T : Tri Z) (s : Symmetric T) (i : Fin 4) (a b : Domain) :
    dir a (dir b (vertical T i)) 0 = - T (horizontal i) (xyz a) (xyz b) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [vertical,horizontal,Fin.lastCases_last,map_zero,ContinuousLinearMap.zero_apply,neg_zero,dconstant]
    simp [dir]
  | cast i =>
    simp only [vertical,horizontal,Fin.lastCases_castSucc]
    let f := ReferenceSliceMetric.slope T i
    have fa : AnalyticAt ℝ f 0 := dirA (LongCubic.analytic_cubic T 0) (axis3 i)
    have ca : AnalyticAt ℝ (f ∘ xyz) 0 :=
      (show AnalyticAt ℝ f (xyz 0) by simpa using fa).comp (xyz.analyticAt 0)
    rw [show (fun p => -ReferenceSliceMetric.slope T i (xyz p)) =
        ((fun _ : Domain => (-1:ℝ)) * (f ∘ xyz)) by funext p; simp [f]]
    rw [ddmul analyticAt_const ca,dconstant,dconstant]
    simp only [Pi.zero_apply,zero_mul,zero_add,neg_one_mul]
    rw [ddlinear xyz fa]
    have h : dir (xyz a) (dir (xyz b) f) 0 = T (axis3 i) (xyz a) (xyz b) :=
      (LongCubic.third T s (axis3 i) (xyz b) (xyz a) 0).trans (s.last (axis3 i) _ _)
    simp only [h,show dir a (0 : Domain → ℝ) 0 = 0 by simp [dir],zero_mul,zero_add]

theorem metric_second (T : Tri Z) (s : Symmetric T) (i j : Fin 4) (a b : Domain) :
    dir a (dir b (metric T i j)) 0 =
      (if i=j then 1 else 0) * ((3/2:ℝ)*(ReferenceSliceMetric.quad (xyz a) (xyz b)+clock a*clock b)) -
      unit j * T (horizontal i) (xyz a) (xyz b) - unit i * T (horizontal j) (xyz a) (xyz b) := by
  let H : Domain → ℝ := (fun _ => hor i j) + vertical T i * vertical T j
  have sc := ReferenceFourMetric.scale_center T
  have vj := ReferenceFourMetric.vertical_center T s
  have ha : AnalyticAt ℝ H 0 := analyticAt_const.add ((vj i).1.mul (vj j).1)
  have h₀ := (ReferenceFourMetric.normalized T s i j).2.1
  change scale T 0 * H 0 = _ at h₀
  rw [sc.2.1,one_mul] at h₀
  have ds (p : Domain) : dir p (scale T) 0 = 0 := by simp [dir,sc.2.2]
  have dv (i : Fin 4) (p : Domain) : dir p (vertical T i) 0 = 0 := by simp [dir,(vj i).2.2]
  have dz : dir a (0 : Domain → ℝ) 0 = 0 := by simp [dir]
  change dir a (dir b (scale T * H)) 0 = _
  rw [ddmul sc.1 ha,scale_second T s,ds,ds,sc.2.1,h₀]
  dsimp only [H]
  rw [ddadd analyticAt_const ((vj i).1.mul (vj j).1),dconstant,dz,
    ddmul (vj i).1 (vj j).1,vertical_second T s,vertical_second T s,dv i,dv i,
    (vj i).2.1,(vj j).2.1]
  unfold unit
  ring

@[simp] theorem xyz_time : xyz timeAxis = 0 := by simp [xyz,timeAxis]
@[simp] theorem xyz_space (a : Fin 3) : xyz (spaceAxis a) = axis3 a := LongThreeCartesian.toZ_basis a
@[simp] theorem clock_time : clock timeAxis = 1 := rfl
@[simp] theorem clock_space (a : Fin 3) : clock (spaceAxis a) = 0 := rfl
@[simp] theorem hor_space (a : Fin 3) : horizontal a.castSucc = axis3 a := by simp [horizontal]
@[simp] theorem hor_time : horizontal (Fin.last 3) = 0 := by simp only [horizontal,Fin.lastCases_last]
@[simp] theorem unit_space (a : Fin 3) : unit a.castSucc = 0 := if_neg (Fin.castSucc_ne_last a)
@[simp] theorem unit_time : unit (Fin.last 3) = 1 := if_pos rfl
theorem quad_axes (a b : Fin 3) :
    ReferenceSliceMetric.quad (axis3 a) (axis3 b) = (if a=b then 1 else 0) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [axis3,LongThreeMetric.sp,LongThreeMetric.axis,LongThreeMetric.t,LongSurfaceCK.dx,LongSurfaceCK.dt,
      ReferenceSliceMetric.quad,ReferenceSliceMetric.x₁,ReferenceSliceMetric.x₂,ReferenceSliceMetric.x₃]

end
end Conformal49.ReferenceFourIntrinsic
