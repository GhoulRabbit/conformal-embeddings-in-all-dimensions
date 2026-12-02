import Conformal49.ReferenceFourMixed
import Conformal49.ReferenceFourInduced

namespace Conformal49.ReferenceFourCenterData
noncomputable section
open Set Filter LongGram
open LongThreeCartesian (X e targetAxis)
open LongThreeSurfaceData (normal3)
open ReferenceFourMixed (g normal)
open ReferenceFourCubic (chosen cross)
open ReferenceSliceMatrix (shape fields head)
open ReferenceFourTraces (position Trace inPlane speed)
open ReferenceFourEvolution (Data)
open ReferenceFourRows (one two)
open CKNormalForm (I A time spatial)
open CKFirstOrder (Fields axis)
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open LongSurfaceRealization (append append_dot)
open FormalCauchy (velocities)
open Schlafli.FourDimAnalyticSlice (Nine)
open Schlafli.DirectionalJetWords (dir)
open scoped ContDiff Topology


theorem data {S V : Set X} (op : IsOpen S) (z : 0∈S) (sub : S⊆V)
    {u : Fields} {F : X → Vec 8} {v : X → Nine} {r} (D : Data g F v r V)
    (ua : ∀ k y, y∈S → AnalyticAt ℝ (u k) (y,0)) (tr : Trace u F v r S) : JetData u := by
  have H := D.1
  have values (x) (hx : x∈S) := ReferenceFourTraces.values op (fun y hy => H.2.2.1 y (sub hy)) ua tr hx
  have start := values 0 z
  obtain ⟨rr,dr,dv⟩ := ReferenceFourMixed.velocity_jets D
  have vz := D.2.2.2.1
  have vp : speed v r 0 = timeVector := by
    unfold speed timeVector
    rw [vz,rr]; rfl
  have st (i : A) : one u (spatial i) 0 = inPlane (targetAxis 5 i) :=
    (start.2.2.2.2.1 i).trans (congrArg inPlane (H.2.2.2.2.2.2.1 i))
  have tv : one u time 0 = timeVector := start.2.2.1.trans vp
  have gradient (k : Fin 10) (i : A) :
      dir (spaceAxis i) (dir timeAxis (u k)) 0 =
        dir (e i) (velocities (fun j y => v y j.castSucc) r (fun y => v y (Fin.last 8)) k) 0 :=
    ReferenceFourTraces.trace_dir op (fun y hy => (tr y hy k).2) z
      (LongSurfaceCK.dirA (ua k 0 z) timeAxis).differentiableAt i
  refine ⟨?_,start.2.1,?_,?_,?_,?_,?_,?_⟩
  · rw [show position u 0 = inPlane (F 0) from start.1,H.2.2.2.2.2.1]
    change append 8 (0,0) = 0
    exact (append 8).map_zero
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [tangent,Fin.lastCases_last] using tv
    | cast a => simpa only [tangent,Fin.lastCases_castSucc] using st a
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show axis (Fin.last 3) = timeAxis from ReferenceFourRows.axes_t]
      exact start.2.2.2.1.trans (by simp [vz])
    | cast a => simpa only [← ReferenceFourRows.axes_sp a] using start.2.2.2.2.2.2 a
  · intro i j
    exact (start.2.2.2.2.2.1 i j).trans (congrArg inPlane (H.2.2.2.2.2.2.2 i j))
  · intro i
    funext k
    induction k using Fin.lastCases with
    | last =>
      have h := gradient (Fin.last 8).castSucc i
      simp only [velocities,Fin.lastCases_castSucc,Fin.lastCases_last] at h
      have r₀ : dir (e i) r 0 = 0 := by simp [dir,dr]
      simpa only [ReferenceFourRows.two,ReferenceFourRows.axes_sp,ReferenceFourRows.axes_t,ReferenceFourMixed.norm_last] using h.trans r₀
    | cast k =>
      have h := gradient k.castSucc.castSucc i
      simp only [velocities,Fin.lastCases_castSucc] at h
      have j := congrFun (dv i) k.castSucc
      exact (show two u (spatial i) time 0 k.castSucc = dir (spaceAxis i) (dir timeAxis (u k.castSucc.castSucc)) 0 by
        simp only [ReferenceFourRows.two,ReferenceFourRows.axes_sp,ReferenceFourRows.axes_t]).trans (h.trans j)
  · intro i j
    have h := ReferenceFourTraces.trace_hessian (f₀:=fun _ => (0:ℝ)) op
      (fun y hy => (values y hy).2.1) (ua 9) z i j
    have c : dir (e j) (fun _ : X => (0:ℝ)) = fun _ => 0 := by funext x; simp [dir]
    rw [c] at h
    simpa [dir] using h
  · intro i
    have h := gradient (Fin.last 9) i
    simp only [velocities,Fin.lastCases_last] at h
    exact h.trans ((congrFun (dv i) (Fin.last 8)).trans (ReferenceFourMixed.norm_last _))

end
end Conformal49.ReferenceFourCenterData
