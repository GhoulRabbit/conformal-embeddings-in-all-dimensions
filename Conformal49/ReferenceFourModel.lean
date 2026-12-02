import Conformal49.ReferenceFourCubic
import Conformal49.ReferenceFourTraces

/-! Coordinate data shared by the Cauchy construction and its geometric
conclusion. The reference map is required to realize all of these data. -/
namespace Conformal49
noncomputable section
open LongGram
open LongThreeCartesian (targetAxis)
open LongThreeSurfaceData (normal3)
open LongSurfaceRealization (append append_dot)
open ReferenceFourTraces (inPlane position)
open ReferenceSliceMatrix (fields shape head)
open ReferenceFourCubic (chosen symmetric)
open ReferenceFourMetric (metric)
open ReferenceFourRows (one two)
open CKFirstOrder (Fields axis)
open CKNormalForm (I A time spatial)
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open Schlafli.DirectionalJetWords (dir)

namespace ReferenceFourMixed
def g := metric chosen
def normal (b : Vec 5) : Vec 9 := inPlane (normal3 b)

theorem norm_dot (b c : Vec 5) : normal b ⬝ᵥ normal c = b ⬝ᵥ c := by
  change append 8 (normal3 b,0) ⬝ᵥ append 8 (normal3 c,0) = _
  rw [append_dot,zero_mul,add_zero,LongThreeRealization.normal3_dot]

theorem perpendicular (i : Fin 3) (b : Vec 5) : targetAxis 5 i ⬝ᵥ normal3 b = 0 := by
  fin_cases i
  · exact LongThreeRealization.tangent_normal b 0
  · exact LongThreeRealization.tangent_normal b 1
  · change LongThreeSurfaceData.transverse 5 ⬝ᵥ normal3 b = 0
    simp [LongThreeSurfaceData.transverse,normal3,LongThreeSurfaceData.lift_eq,append_dot]

theorem first_zero (i j : Fin 4) : fderiv ℝ (g i j) 0 = 0 := (ReferenceFourMetric.normalized chosen symmetric i j).2.2
theorem value (i j : Fin 4) : g i j 0 = (if i=j then 1 else 0) := (ReferenceFourMetric.normalized chosen symmetric i j).2.1

theorem norm_cast (b : Vec 5) (k : Fin 8) : normal b k.castSucc = normal3 b k :=
  LongSurfaceRealization.append_cast _ _
theorem norm_last (b : Vec 5) : normal b (Fin.last 8) = 0 := LongSurfaceRealization.append_last _
theorem head_norm (b : Vec 5) : head (normal b) = normal3 b := funext (norm_cast b)
end ReferenceFourMixed
open ReferenceFourMixed (normal g)
open ReferenceFourCubic (cross)
namespace ReferenceFourCenterData
def timeVector : Vec 9 := append 8 (0,1)
def tangent (i : I) : Vec 9 := Fin.lastCases timeVector (fun a => inPlane (targetAxis 5 a)) i

structure JetData (u : Fields) : Prop where
  position_zero : position u 0 = 0
  log_zero : u 9 0 = 0
  tangent_first : ∀ i, one u i 0 = tangent i
  log_first : ∀ i, dir (axis i) (u 9) 0 = 0
  space_second : ∀ i j, two u (spatial i) (spatial j) 0 = normal (shape i j)
  mixed_second : ∀ i, two u (spatial i) time 0 = normal (cross i)
  log_space : ∀ i j, dir (spaceAxis i) (dir (spaceAxis j) (u 9)) 0 = 0
  log_mixed : ∀ i, dir (spaceAxis i) (dir timeAxis (u 9)) 0 = 0
end ReferenceFourCenterData

namespace ReferenceFourGerm
open ReferenceFourCenterData (tangent)
structure Model (O : Set Domain) (G : Domain → Vec 9) (u : Domain → ℝ) : Prop where
  isOpen : IsOpen O
  center : 0∈O
  map_analytic : AnalyticOnNhd ℝ G O
  scalar_analytic : AnalyticOnNhd ℝ u O
  metric : ∀ p ∈ O, ∀ i j, dir (axis i) G p ⬝ᵥ dir (axis j) G p = ScaledMetricJets.scaled u (g i j) p
  value : G 0 = 0
  first : ∀ i, dir (axis i) G 0 = tangent i
  second : ∀ i j, dir (axis i) (dir (axis j) G) 0 = normal (ReferenceFrame.transformed i j)
  scalar_zero : u 0 = 0
  scalar_first : ∀ i, dir (axis i) u 0 = 0
  scalar_second : ∀ i j, dir (axis i) (dir (axis j) u) 0 = 0
end ReferenceFourGerm
end
end Conformal49
