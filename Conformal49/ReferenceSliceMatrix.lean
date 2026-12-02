import Conformal49.LongThreeCartesian
import Conformal49.ReferenceFlags
import Conformal49.AnalyticSliceCK

namespace Conformal49.ReferenceSliceMatrix
noncomputable section
open Set Filter LongGram LongThreeCartesian
open LongSurfaceRealization (append ex et normal into_eq)
open LongThreeSurfaceData (tangent transverse normal3 lift_eq)
open LongSurfaceCK (linear_dir dirA)
open Schlafli.DirectionalJetWords (dir dir_congr)
open Schlafli.FourDimAnalyticSlice (part sliceMatrix)
open Schlafli.FourDimSeed (slots)
open scoped ContDiff Topology

private def coord (k : Fin 8) : Vec 8 →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 8 => ℝ) k
def fields (F : X → Vec 8) (k : Fin 8) (p : X) := F p k
theorem first {F : X → Vec 8} {p : X} (a : AnalyticAt ℝ F p) (i : Fin 3) (k : Fin 8) :
    part i (fields F k) p = dir (e i) F p k := linear_dir (coord k) a.differentiableAt (e i)

theorem second' {F : X → Vec 8} {p : X} (a : AnalyticAt ℝ F p) (i j : Fin 3) (k : Fin 8) :
    part i (part j (fields F k)) p = dir (e i) (dir (e j) F) p k := by
  have eq : part j (fields F k) =ᶠ[𝓝 p] fun z => coord k (dir (e j) F z) := by
    filter_upwards [a.eventually_analyticAt] with z h using first h j k
  exact (congrArg (fun A : X →L[ℝ] ℝ => A (e i)) eq.fderiv_eq).trans
    (linear_dir (coord k) (dirA a (e j)).differentiableAt (e i))

def upper (i : Fin 3) : Fin 9 := ⟨i.val,by omega⟩
def lower (j : Fin 6) : Fin 9 := ⟨j.val+3,by omega⟩
def head {n : ℕ} (w : Vec (n+1)) : Vec n := fun i => w i.castSucc
theorem append_pair {n : ℕ} (b : Vec n) (r : ℝ) (w : Vec (n+1)) :
    append n (b,r) ⬝ᵥ w = b ⬝ᵥ head w + r * w (Fin.last n) := by
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [LongSurfaceRealization.append_cast,LongSurfaceRealization.append_last]
  rfl

private theorem coords_append {n : ℕ} (s : ℝ) (b : Vec n) :
    LongSurfaceRealization.coords n (s,b) = append n (b,s) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [LongSurfaceRealization.coord_last,LongSurfaceRealization.append_last]
  | cast i => rw [LongSurfaceRealization.coord_cast,LongSurfaceRealization.append_cast]

theorem normal_pair (b : Vec 5) (w : Vec 8) :
    normal3 b ⬝ᵥ w = head (head (head w)) ⬝ᵥ b := by
  simp only [normal3,lift_eq,normal,into_eq,coords_append,append_pair,zero_mul,add_zero]
  exact dotProduct_comm _ _

theorem tangent_values (w : Vec 8) :
    targetAxis 5 0 ⬝ᵥ w = head (head w) (Fin.last 5) ∧
    targetAxis 5 1 ⬝ᵥ w = head w (Fin.last 6) ∧ targetAxis 5 2 ⬝ᵥ w = w (Fin.last 7) := by
  change tangent 5 0 ⬝ᵥ w = _ ∧ tangent 5 1 ⬝ᵥ w = _ ∧ transverse 5 ⬝ᵥ w = _
  simp [tangent,transverse,ex,et,into_eq,lift_eq,coords_append,append_pair]

abbrev shape (i j : Fin 3) := ReferenceFrame.transformed i.castSucc j.castSucc

/-- The actual matrix of the three coordinate derivatives, six coordinate
Hessians and the scalar column is nonsingular for the paper's slice. -/
theorem regular {U : Set X} {F : X → Vec 8} {g : Fin 3 → Fin 3 → X → ℝ}
    (H : Slice g shape F U) (g₀ : ∀ i j, g i j 0 = (1 : ReferenceFrame.Sym3) i j) :
    (sliceMatrix (fields F) g 0).det ≠ 0 := by
  obtain ⟨_,z,a,_,_,_,df,ddf⟩ := H
  have fa := a 0 z
  let A := sliceMatrix (fields F) g 0
  have top (i : Fin 3) (k : Fin 8) : A (upper i) k.castSucc = targetAxis 5 i k := by
    change (if _ : i.val < 3 then (if hc : k.val < 8 then part i (fields F ⟨k.val,hc⟩) 0 else 0) else _) = _
    simp only [dif_pos i.isLt,dif_pos k.isLt]
    exact (first fa i k).trans (congrFun (df i) k)
  have topLast (i : Fin 3) : A (upper i) (Fin.last 8) = 0 := by
    unfold A sliceMatrix
    rw [dif_pos (show (upper i).val < 3 from i.isLt),dif_neg (show ¬(Fin.last 8).val < 8 by decide)]
  have hn (s : Fin 6) : ¬(lower s).val < 3 := by change ¬s.val + 3 < 3; omega
  have idx (s : Fin 6) (h : (lower s).val-3 < 6) : (⟨(lower s).val-3,h⟩ : Fin 6) = s := by
    apply Fin.ext
    change s.val+3-3 = s.val
    omega
  have bot (s : Fin 6) (k : Fin 8) : A (lower s) k.castSucc = normal3 (shape (slots s).1 (slots s).2) k := by
    unfold A sliceMatrix
    simp only [dif_neg (hn s),dif_pos (show k.castSucc.val < 8 from k.isLt),idx]
    exact (second' fa (slots s).1 (slots s).2 k).trans (congrFun (ddf _ _) k)
  have botLast (s : Fin 6) : A (lower s) (Fin.last 8) = (1 : ReferenceFrame.Sym3) (slots s).1 (slots s).2 := by
    unfold A sliceMatrix
    simp only [dif_neg (hn s),dif_neg (show ¬(Fin.last 8).val < 8 by decide),idx,g₀]
  intro hz
  obtain ⟨w,wn,wz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  change A.mulVec w = 0 at wz
  have hu (i : Fin 3) : targetAxis 5 i ⬝ᵥ head w = 0 := by
    have h := congrFun wz (upper i)
    change (∑ k, A (upper i) k * w k) = 0 at h
    rw [Fin.sum_univ_castSucc] at h
    simpa only [top,topLast,zero_mul,add_zero] using h
  let c := head (head (head (head w)))
  let b := w (Fin.last 8)
  have hb (s : Fin 6) : c ⬝ᵥ shape (slots s).1 (slots s).2 + b*(1:ReferenceFrame.Sym3) (slots s).1 (slots s).2 = 0 := by
    have h := congrFun wz (lower s)
    change (∑ k, A (lower s) k * w k) = 0 at h
    rw [Fin.sum_univ_castSucc] at h
    simp only [bot,botLast] at h
    change normal3 _ ⬝ᵥ head w + _ = 0 at h
    rw [normal_pair,mul_comm ((1:ReferenceFrame.Sym3) _ _)] at h
    exact h
  have all (i j : Fin 3) : c ⬝ᵥ shape i j + b*(1:ReferenceFrame.Sym3) i j = 0 := by
    have slots_cover : ∀ i j : Fin 3, ∃ s, slots s = (i,j) ∨ slots s = (j,i) := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    obtain ⟨s,h|h⟩ := slots_cover i j
    · let row (p : Fin 3 × Fin 3) := c ⬝ᵥ shape p.1 p.2 + b*(1:ReferenceFrame.Sym3) p.1 p.2
      exact (congrArg row h).symm.trans (hb s)
    · have flip : (1:ReferenceFrame.Sym3) j i = (1:ReferenceFrame.Sym3) i j := by simp [Matrix.one_apply,eq_comm]
      let row (p : Fin 3 × Fin 3) := c ⬝ᵥ shape p.1 p.2 + b*(1:ReferenceFrame.Sym3) p.1 p.2
      have rev : c ⬝ᵥ shape j i + b*(1:ReferenceFrame.Sym3) j i = 0 := (congrArg row h).symm.trans (hb s)
      rwa [show shape j i = shape i j from ReferenceFrame.transformed_sym _ _,flip] at rev
  have flag := ReferenceFrame.slice_separates c b all
  have zeros := tangent_values (head w)
  have x := zeros.1.symm.trans (hu 0)
  have y := zeros.2.1.symm.trans (hu 1)
  have z := zeros.2.2.symm.trans (hu 2)
  apply wn
  funext k
  induction k using Fin.lastCases with
  | last => exact congrArg Prod.snd flag
  | cast k =>
    induction k using Fin.lastCases with
    | last => exact z
    | cast k =>
      induction k using Fin.lastCases with
      | last => exact y
      | cast k =>
        induction k using Fin.lastCases with
        | last => exact x
        | cast k => exact congrFun (congrArg Prod.fst flag) k

end
end Conformal49.ReferenceSliceMatrix
