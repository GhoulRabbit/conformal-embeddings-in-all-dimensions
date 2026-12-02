import Conformal49.ReferenceFourMetric

/-! Extend the constructed, noncharacteristic Cauchy surface using the
ten equations of the four-dimensional reference problem. Every input to
the geometric initial-value system is supplied by the polynomial metric
and the chosen symmetric cubic time change. -/
namespace Conformal49.ReferenceFourEvolution
noncomputable section
open Set LongGram LongThreeMetric
open LongThreeCartesian (X Slice)
open LongCubic (Tri Symmetric)
open ReferenceSliceMatrix (shape fields)
open ReferenceFourMetric (metric)
open AnalyticMetricConstraints (Domain spaceAxis timeAxis)
open CKFirstOrder (tangentialMetric HasLocalEvolution)
open FormalCauchy (positions velocities)
open Schlafli.FourDimAnalyticSlice (sliceMatrix sliceRhs Nine)
open Schlafli.DirectionalJetWords (dir)
open LongSurfaceCK (dirA)
open scoped ContDiff Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 700000

def trace (f : Domain → ℝ) (x : X) := f (x,0)
private theorem traceA {f : Domain → ℝ} (a : AnalyticAt ℝ f 0) : AnalyticAt ℝ (trace f) 0 :=
  a.comp (f:=fun x : X => (x,(0:ℝ))) ((analyticAt_id : AnalyticAt ℝ (id : X → X) 0).prod analyticAt_const)

def mix (g : CKFirstOrder.Metric) (i : Fin 3) := trace (g (Fin.last 3) i.castSucc)
def tt (g : CKFirstOrder.Metric) := trace (g (Fin.last 3) (Fin.last 3))
def gamma (g : CKFirstOrder.Metric) (i j : Fin 3) : X → ℝ :=
  trace (fun p => (dir (spaceAxis i) (g j.castSucc (Fin.last 3)) p +
    dir (spaceAxis j) (g i.castSucc (Fin.last 3)) p - dir timeAxis (g i.castSucc j.castSucc) p)/2)

/-- The constructed initial data, including the signed positive root and
all nine linear Cauchy equations, on one open slice. -/
def Data (g : CKFirstOrder.Metric) (F : X → Vec 8) (v : X → Nine) (r : X → ℝ) (V : Set X) : Prop :=
  Slice (tangentialMetric g) shape F V ∧ AnalyticOnNhd ℝ v V ∧ AnalyticOnNhd ℝ r V ∧ v 0 = 0 ∧
  ∀ y ∈ V, (sliceMatrix (fields F) (tangentialMetric g) y).det ≠ 0 ∧
    (sliceMatrix (fields F) (tangentialMetric g) y).mulVec (v y) = sliceRhs (mix g) (gamma g) y ∧
    0 < r y ∧ (∑ i : Fin 8, (v y i.castSucc)^2) + (r y)^2 = tt g y

private theorem restrict {g B} {F : X → Vec 8} {U W : Set X} (h : Slice g B F U)
    (ow : IsOpen W) (z : 0∈W) (sub : W ⊆ U) : Slice g B F W := by
  obtain ⟨_,_,an,emb,met,c,d,dd⟩ := h
  refine ⟨ow,z,fun x hx => an x (sub hx),?_,fun x hx => met x (sub hx),c,d,dd⟩
  exact emb.comp (Topology.IsEmbedding.inclusion sub)

private theorem extend_data (g : CKFirstOrder.Metric) (U : Set X) (F : X → Vec 8)
    (H : Slice (tangentialMetric g) shape F U)
    (hd : (sliceMatrix (fields F) (tangentialMetric g) (0:X)).det ≠ 0)
    (ag : ∀ i j, AnalyticAt ℝ (g i j) 0)
    (center : ∀ i j, g i j 0 = if i=j then 1 else 0)
    (dt : ∀ i j, fderiv ℝ (g i j) 0 = 0) :
    ∃ (V : Set X) (v : X → Nine) (r : X → ℝ), Data g F v r V := by
  have hf (i : Fin 8) : AnalyticAt ℝ (fields F i) 0 := analyticAt_pi_iff.mp (H.2.2.1 0 H.2.1) i
  have htg (i j : Fin 3) : AnalyticAt ℝ (tangentialMetric g i j) 0 := traceA (ag i.castSucc j.castSucc)
  have mg (i : Fin 3) : AnalyticAt ℝ (mix g i) 0 := traceA (ag _ _)
  have hG (i j : Fin 3) : AnalyticAt ℝ (gamma g i j) 0 := by
    apply traceA
    exact ((((dirA (ag _ _) (spaceAxis i)).add (dirA (ag _ _) (spaceAxis j))).sub
      (dirA (ag _ _) timeAxis)).div analyticAt_const (by norm_num))
  have zero : sliceRhs (mix g) (gamma g) 0 = 0 := by
    funext k
    unfold sliceRhs
    split
    · change g (Fin.last 3) _ 0 = 0
      rw [center,if_neg (Ne.symm (Fin.castSucc_ne_last _))]
    · change (_ + _ - _) / 2 = 0
      simp only [dir,show ((0:X),(0:ℝ)) = (0:Domain) from rfl,dt,ContinuousLinearMap.zero_apply]
      norm_num
  have pos : 0 < tt g 0 := by change 0 < g _ _ 0; rw [center,if_pos rfl]; norm_num
  have tA : AnalyticAt ℝ (tt g) (0:X) := traceA (ag (Fin.last 3) (Fin.last 3))
  obtain ⟨W,v,r,ow,wz,va,ra,vz,eqs⟩ := Schlafli.FourDimAnalyticSlice.cauchy_data
    (fields F) (tangentialMetric g) (mix g) (gamma g) (tt g) (0:X) hf htg mg hG tA (by exact hd) zero pos
  let V := U ∩ W
  have sub : V ⊆ U := inter_subset_left
  have v₀ : 0∈V := ⟨H.2.1,wz⟩
  refine ⟨V,v,r,restrict H (H.1.inter ow) v₀ sub,fun y hy => va y hy.2,
    fun y hy => ra y hy.2,vz,fun y hy => eqs y hy.2⟩

attribute [local irreducible] ReferenceFourMetric.metric Schlafli.FourDimAnalyticSlice.sliceMatrix

theorem data
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec 7))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (LongThreeCK.State (Vec 8))))
    (T : Tri Z) (s : Symmetric T) :
    ∃ (V : Set X) (F : X → Vec 8) (v : X → Nine) (r : X → ℝ), Data (metric T) F v r V := by
  obtain ⟨U,F,H,hd⟩ := ReferenceFourMetric.surface ck₁ ck₂ T s
  obtain ⟨V,v,r,h⟩ := extend_data (metric T) U F H (by
    with_reducible exact hd)
    (fun i j => (ReferenceFourMetric.normalized T s i j).1)
    (fun i j => (ReferenceFourMetric.normalized T s i j).2.1)
    (fun i j => (ReferenceFourMetric.normalized T s i j).2.2)
  exact ⟨V,F,v,r,h⟩

/-- The paper's explicit metric and its actual slice give an analytic
solution of all ten evolution equations with both traces on a true
four-dimensional neighborhood. Only classical analytic existence is an input. -/
theorem evolution
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec 7))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (LongThreeCK.State (Vec 8))))
    (ck₃ : CKProlongation.ZeroDataCK 3 (CKProlongation.Aug 3 CKFirstOrder.State))
    (T : Tri Z) (s : Symmetric T) :
    ∃ (V : Set X) (F : X → Vec 8) (v : X → Nine) (r : X → ℝ), Data (metric T) F v r V ∧
      HasLocalEvolution (metric T) (positions (fields F) 0)
        (velocities (fun k y => v y k.castSucc) r (fun y => v y (Fin.last 8))) 0 := by
  obtain ⟨V,F,v,r,D⟩ := data ck₁ ck₂ T s
  obtain ⟨H,va,ra,v₀,eqs⟩ := D
  have z := H.2.1
  refine ⟨V,F,v,r,⟨H,va,ra,v₀,eqs⟩,?_⟩
  apply CKFirstOrder.local_evolution_from_slice (CKProlongation.firstOrderCK_of_zero_data ck₃) (metric T)
    (fields F) (fun k y => v y k.castSucc) (0 : X → ℝ) r (fun y => v y (Fin.last 8)) (0:X)
  · exact fun i => analyticAt_pi_iff.mp (H.2.2.1 0 z) i
  · exact fun i => analyticAt_pi_iff.mp (va 0 z) i.castSucc
  · exact analyticAt_const
  · exact ra 0 z
  · exact analyticAt_pi_iff.mp (va 0 z) (Fin.last 8)
  · exact fun i j => (ReferenceFourMetric.normalized T s i j).1
  · exact (eqs (0:X) z).1
  · exact (eqs (0:X) z).2.2.1.ne'

end
end Conformal49.ReferenceFourEvolution
