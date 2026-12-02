import Conformal49.ReferenceFourIntrinsic
import Conformal49.ReferenceFourEvolution

/-! The specific cubic that prescribes all three mixed fourth-direction
jets of the analytic reference, and its effect on the nine Cauchy rows. -/
namespace Conformal49.ReferenceFourCubic
noncomputable section
open LongGram LongThreeMetric ReferenceFourIntrinsic
open ReferenceFourMetric (metric xyz clock)
open LongThreeCartesian (axis3 e X)
open ReferenceSliceMatrix (shape)
open LongCubic (Tri Symmetric)
open LongSurfaceCK (dirA)
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open Schlafli.DirectionalJetWords (dir)
open ReferenceFourEvolution (gamma)
open scoped Topology ContDiff

def cross (a : Fin 3) := ReferenceFrame.transformed a.castSucc (Fin.last 3)
def pure := ReferenceFrame.transformed (Fin.last 3) (Fin.last 3)
def pair (a b c : Fin 3) := shape a b ⬝ᵥ cross c

private theorem swap_first (a b c : Fin 3) : pair a b c = pair b a c := by
  unfold pair shape; rw [ReferenceFrame.transformed_sym a.castSucc b.castSucc]
private theorem swap_outer (a b c : Fin 3) : pair a b c = pair c b a := by
  have h := ReferenceFrame.gauss a.castSucc c.castSucc b.castSucc (Fin.last 3)
  have zero (i : Fin 3) : (1 : Schlafli.RealGauss.SymForm) i.castSucc (Fin.last 3) = 0 :=
    by rw [Matrix.one_apply,if_neg (Fin.castSucc_ne_last i)]
  rw [zero,zero,mul_zero,zero_mul,sub_zero,mul_zero] at h
  exact (sub_eq_zero.mp h).trans (dotProduct_comm _ _)
private theorem swap_last (a b c : Fin 3) : pair a b c = pair a c b :=
  (swap_first a b c).trans ((swap_outer b a c).trans (swap_first c a b))

def coord (i : Fin 3) : Z →L[ℝ] ℝ := ![ReferenceSliceMetric.x₁,ReferenceSliceMetric.x₂,ReferenceSliceMetric.x₃] i
def chosen : Tri Z := ∑ i, ∑ j, ∑ k, (-pair i j k) •
  (coord i).smulRight ((coord j).smulRight (coord k))
attribute [local irreducible] ReferenceFrame.transformed pair coord
private theorem expand (x y z : Z) : chosen x y z =
    ∑ i, ∑ j, ∑ k, (-pair i j k) * (coord i x * (coord j y * coord k z)) := by
  simp only [chosen,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]

theorem symmetric : Symmetric chosen := by
  constructor
  · intro x y z
    rw [expand,expand,Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    rw [swap_first j i k]; ring
  · intro x y z
    rw [expand,expand]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    rw [swap_last i k j]; ring

private theorem coord_axis (i j : Fin 3) : coord i (axis3 j) = (if i=j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [coord,axis3,LongThreeMetric.sp,LongThreeMetric.t,LongThreeMetric.axis,
    LongSurfaceCK.dx,LongSurfaceCK.dt,ReferenceSliceMetric.x₁,ReferenceSliceMetric.x₂,ReferenceSliceMetric.x₃]

theorem axes (a b c : Fin 3) : chosen (axis3 a) (axis3 b) (axis3 c) = -pair a b c := by
  simp [expand,coord_axis,ite_mul,mul_ite]

private theorem derivative_gamma (T : Tri Z) (s : Symmetric T) (i j k : Fin 3) :
    dir (e k) (gamma (metric T) i j) 0 =
    (dir (spaceAxis k) (dir (spaceAxis i) (metric T j.castSucc (Fin.last 3))) 0 +
     dir (spaceAxis k) (dir (spaceAxis j) (metric T i.castSucc (Fin.last 3))) 0 -
     dir (spaceAxis k) (dir timeAxis (metric T i.castSucc j.castSucc)) 0)/2 := by
  let F := dir (spaceAxis i) (metric T j.castSucc (Fin.last 3))
  let G := dir (spaceAxis j) (metric T i.castSucc (Fin.last 3))
  let H := dir timeAxis (metric T i.castSucc j.castSucc)
  let P := F+G-H
  let I := ContinuousLinearMap.inl ℝ X ℝ
  have fa : AnalyticAt ℝ F 0 := dirA (ReferenceFourMetric.normalized T s _ _).1 _
  have ga : AnalyticAt ℝ G 0 := dirA (ReferenceFourMetric.normalized T s _ _).1 _
  have ha : AnalyticAt ℝ H 0 := dirA (ReferenceFourMetric.normalized T s _ _).1 _
  have pa : AnalyticAt ℝ P 0 := (fa.add ga).sub ha
  let Q := P*(fun _ => (2:ℝ)⁻¹)
  have qa : AnalyticAt ℝ Q (I 0) := by
    rw [map_zero]; exact pa.mul analyticAt_const
  have eq : gamma (metric T) i j = Q ∘ I := by funext z; simp [Q,P,F,G,H,I,gamma,ReferenceFourEvolution.trace,div_eq_mul_inv]
  rw [eq,LongThreeCK.dir_comp_linear I qa.differentiableAt,map_zero]
  change dir (spaceAxis k) (P*(fun _ => (2:ℝ)⁻¹)) 0 = _
  rw [LongThreePullback.dmul pa analyticAt_const,show dir (spaceAxis k) (fun _ : Domain => (2:ℝ)⁻¹) = 0 from dconstant _ _]
  simp only [Pi.zero_apply,mul_zero,add_zero]
  rw [show P = F+G-H from rfl,LongThreePullback.dsub (fa.add ga) ha,LongThreePullback.dadd fa ga]
  rfl

theorem gamma_rate (a b c : Fin 3) :
    dir (e c) (gamma (metric chosen) a b) 0 = shape a b ⬝ᵥ cross c := by
  rw [derivative_gamma chosen symmetric]
  simp only [metric_second _ symmetric,xyz_space,xyz_time,clock_time,clock_space,
    hor_space,hor_time,unit_space,unit_time,zero_mul,one_mul,mul_zero,add_zero,sub_zero,map_zero,
    ContinuousLinearMap.zero_apply,if_neg (Fin.castSucc_ne_last _),axes,neg_neg]
  rw [swap_last b c a,swap_first b a c,swap_last a c b]
  unfold pair
  ring

theorem mixed_time_second (a b : Fin 3) :
    dir timeAxis (dir (spaceAxis a) (metric chosen (Fin.last 3) b.castSucc)) 0 = 0 := by
  rw [metric_second chosen symmetric]
  simp only [if_neg (Ne.symm (Fin.castSucc_ne_last b)),zero_mul,xyz_time,xyz_space,hor_space,hor_time,
    unit_space,unit_time,map_zero,ContinuousLinearMap.zero_apply,mul_zero,sub_zero]

theorem space_time_second (a b : Fin 3) :
    dir timeAxis (dir timeAxis (metric chosen a.castSucc b.castSucc)) 0 = (if a=b then 1 else 0)*(3/2:ℝ) := by
  rw [metric_second chosen symmetric]
  simp only [Fin.castSucc_inj,xyz_time,clock_time,map_zero,ContinuousLinearMap.zero_apply,unit_space,zero_mul,sub_zero,
    zero_add,one_mul,mul_one]

theorem time_space_second (a b : Fin 3) :
    dir (spaceAxis a) (dir (spaceAxis b) (metric chosen (Fin.last 3) (Fin.last 3))) 0 = (3/2:ℝ)*(if a=b then 1 else 0) := by
  rw [metric_second chosen symmetric]
  simp only [if_pos rfl,if_true,unit_time,xyz_space,hor_time,clock_space,quad_axes,map_zero,ContinuousLinearMap.zero_apply,
    zero_mul,add_zero,one_mul,sub_zero]

theorem last_gauss (a b : Fin 3) : shape a b ⬝ᵥ pure - cross a ⬝ᵥ cross b = (-3/2:ℝ)*(if a=b then 1 else 0) := by
  have eq := ReferenceFrame.gauss a.castSucc (Fin.last 3) b.castSucc (Fin.last 3)
  have z (i : Fin 3) : (1 : Schlafli.RealGauss.SymForm) i.castSucc (Fin.last 3) = 0 :=
    by rw [Matrix.one_apply,if_neg (Fin.castSucc_ne_last i)]
  rw [z,zero_mul,sub_zero,ReferenceFrame.transformed_sym (Fin.last 3) b.castSucc] at eq
  simpa only [Matrix.one_apply,if_pos rfl,if_true,mul_one,Fin.castSucc_inj] using eq

def cart : Tri X := LongCubic.tensor (fun a b c => -pair a b c)
theorem cart_sym : Symmetric cart := LongCubic.symmetric_tensor _ (fun a b c => congrArg Neg.neg (swap_first a b c))
  (fun a b c => congrArg Neg.neg (swap_last a b c))
private theorem coord_toZ (i : Fin 3) (x : X) : coord i (LongThreeCartesian.toZ x) = x i := by
  unfold coord
  fin_cases i <;> rfl
theorem in_cart (x y z : X) : chosen (LongThreeCartesian.toZ x) (LongThreeCartesian.toZ y) (LongThreeCartesian.toZ z) = cart x y z := by
  rw [expand,cart,LongCubic.expand]
  simp only [coord_toZ]

theorem cubic_cart (x : X) : LongCubic.cubic chosen (LongThreeCartesian.toZ x) = LongCubic.cubic cart x := by
  simp only [LongCubic.cubic,in_cart]
theorem slope_cart (a : Fin 3) (x : X) : ReferenceSliceMetric.slope chosen a (LongThreeCartesian.toZ x) =
    dir (e a) (LongCubic.cubic cart) x := by
  simp only [ReferenceSliceMetric.slope,LongCubic.first chosen symmetric,LongCubic.first cart cart_sym]
  rw [←LongThreeCartesian.toZ_basis a,in_cart]

end
end Conformal49.ReferenceFourCubic
