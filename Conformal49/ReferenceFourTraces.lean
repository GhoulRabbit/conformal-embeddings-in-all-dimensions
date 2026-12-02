import Conformal49.ReferenceFourRows
import Conformal49.ReferenceFourSliceRows

/-! Positions, velocities and spatial Hessians on the time-zero slice
of the same ten-field analytic solution. -/
namespace Conformal49.ReferenceFourTraces
noncomputable section
open Set Filter LongGram
open LongThreeCartesian (X e)
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open CKFirstOrder (Fields)
open CKNormalForm (time spatial I A)
open ReferenceFourRows (one two scaled christ)
open ReferenceFourEvolution (Data mix tt gamma)
open ReferenceSliceMatrix (fields head)
open LongSurfaceRealization (append append_dot)
open FormalCauchy (positions velocities)
open Schlafli.FourDimAnalyticSlice (Nine part)
open Schlafli.DirectionalJetWords (dir dir_congr)
open scoped Topology ContDiff
set_option maxRecDepth 6000

def position (u : Fields) (z : Domain) : Vec 9 := fun k => u k.castSucc z
def speed (v : X → Nine) (r : X → ℝ) (x : X) : Vec 9 := append 8 (head (v x),r x)
def inPlane (h : Vec 8) : Vec 9 := append 8 (h,0)

def Trace (u : Fields) (f : X → Vec 8) (v : X → Nine) (r : X → ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ k, u k (x,0) = positions (fields f) 0 k x ∧
    dir timeAxis (u k) (x,0) = velocities (fun j y => v y j.castSucc) r (fun y => v y (Fin.last 8)) k x

def includeSlice : X →L[ℝ] Domain := (ContinuousLinearMap.id ℝ X).prod 0

theorem trace_dir {S : Set X} (op : IsOpen S) {f : Domain → ℝ} {f₀ : X → ℝ}
    (eq : ∀ x∈S, f (x,0) = f₀ x) {x : X} (hx : x∈S) (fa : DifferentiableAt ℝ f (x,0)) (a : A) :
    dir (spaceAxis a) f (x,0) = dir (e a) f₀ x := by
  have h : dir (e a) (f ∘ includeSlice) x = dir (spaceAxis a) f (x,0) :=
    LongThreeCK.dir_comp_linear includeSlice fa (e a)
  exact h.symm.trans (dir_congr op eq (e a) hx)

theorem trace_hessian {S : Set X} (op : IsOpen S) {f : Domain → ℝ} {f₀ : X → ℝ}
    (eq : ∀ x∈S, f (x,0) = f₀ x) (fa : ∀ x∈S, AnalyticAt ℝ f (x,0)) {x : X} (hx : x∈S) (a b : A) :
    dir (spaceAxis a) (dir (spaceAxis b) f) (x,0) = dir (e a) (dir (e b) f₀) x :=
  trace_dir op (fun y hy => trace_dir op eq hy (fa y hy).differentiableAt b)
    hx (LongSurfaceCK.dirA (fa x hx) (spaceAxis b)).differentiableAt a

theorem values {S : Set X} (op : IsOpen S) {u : Fields} {F : X → Vec 8} {v : X → Nine} {r}
    (fa : AnalyticOnNhd ℝ F S) (ua : ∀ k x, x∈S → AnalyticAt ℝ (u k) (x,0))
    (tr : Trace u F v r S) {x : X} (hx : x∈S) :
    position u (x,0) = inPlane (F x) ∧ u 9 (x,0) = 0 ∧
    one u time (x,0) = speed v r x ∧ dir timeAxis (u 9) (x,0) = v x (Fin.last 8) ∧
    (∀ a, one u (spatial a) (x,0) = inPlane (dir (e a) F x)) ∧
    (∀ a b, two u (spatial a) (spatial b) (x,0) = inPlane (dir (e a) (dir (e b) F) x)) ∧
    ∀ a, dir (spaceAxis a) (u 9) (x,0) = 0 := by
  have ftr (k : Fin 10) (y : X) (hy : y∈S) := (tr y hy k).1
  have f₀ (k : Fin 8) (y : X) (hy : y∈S) : u k.castSucc.castSucc (y,0) = fields F k y := by
    simpa only [positions,Fin.lastCases_castSucc] using ftr k.castSucc.castSucc y hy
  have ext₀ (y : X) (hy : y∈S) : u (Fin.last 8).castSucc (y,0) = 0 := by
    simpa only [positions,Fin.lastCases_castSucc,Fin.lastCases_last] using ftr (Fin.last 8).castSucc y hy
  have log₀ (y : X) (hy : y∈S) : u 9 (y,0) = 0 := by
    simpa only [positions,Fin.lastCases_last] using ftr (Fin.last 9) y hy
  refine ⟨?_,log₀ x hx,?_,?_,?_,?_,?_⟩
  · funext k
    induction k using Fin.lastCases with
    | last => simpa only [position,inPlane,LongSurfaceRealization.append_last] using ext₀ x hx
    | cast j => simpa only [position,inPlane,LongSurfaceRealization.append_cast] using f₀ j x hx
  · funext k
    induction k using Fin.lastCases with
    | last => simpa only [ReferenceFourRows.one,ReferenceFourRows.axes_t,speed,LongSurfaceRealization.append_last,
        velocities,Fin.lastCases_castSucc,Fin.lastCases_last] using (tr x hx (Fin.last 8).castSucc).2
    | cast j => simpa only [ReferenceFourRows.one,ReferenceFourRows.axes_t,speed,LongSurfaceRealization.append_cast,
        velocities,Fin.lastCases_castSucc,head] using (tr x hx j.castSucc.castSucc).2
  · simpa only [velocities,Fin.lastCases_last] using (tr x hx (Fin.last 9)).2
  · intro a
    funext k
    induction k using Fin.lastCases with
    | last =>
      simpa only [ReferenceFourRows.one,ReferenceFourRows.axes_sp,inPlane,LongSurfaceRealization.append_last,
        dir,fderiv_const,ContinuousLinearMap.zero_apply] using
        (trace_dir (f₀:=fun _ => (0:ℝ)) op ext₀ hx (ua _ x hx).differentiableAt a)
    | cast j =>
      simpa only [ReferenceFourRows.one,ReferenceFourRows.axes_sp,inPlane,LongSurfaceRealization.append_cast] using
        (trace_dir op (f₀ j) hx (ua _ x hx).differentiableAt a).trans (ReferenceSliceMatrix.first (fa x hx) a j)
  · intro a b
    funext k
    induction k using Fin.lastCases with
    | last =>
      have d : dir (e b) (fun _ : X => (0:ℝ)) = 0 := by funext y; simp [dir]
      have dd : dir (e a) (0 : X → ℝ) x = 0 := by simp [dir]
      simpa only [ReferenceFourRows.two,ReferenceFourRows.axes_sp,inPlane,LongSurfaceRealization.append_last,d,dd] using
        trace_hessian (f₀:=fun _ => (0:ℝ)) op ext₀ (ua _) hx a b
    | cast j =>
      simpa only [ReferenceFourRows.two,ReferenceFourRows.axes_sp,inPlane,LongSurfaceRealization.append_cast] using
        (trace_hessian op (f₀ j) (ua _) hx a b).trans (ReferenceSliceMatrix.second' (fa x hx) a b j)
  · intro a
    have d : dir (e a) (fun _ : X => (0:ℝ)) x = 0 := by simp [dir]
    exact (trace_dir (f₀:=fun _ => (0:ℝ)) op log₀ hx (ua _ x hx).differentiableAt a).trans d

end
end Conformal49.ReferenceFourTraces
