import Conformal49.LongThreeEvolution
import Conformal49.LongThreeNormalize

/-! Insert the Cauchy surface in a hyperplane, append its transverse
velocity, and verify the six independent columns of the evolution system. -/
namespace Conformal49.LongThreeSurfaceData
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeCK LongThreeEquation LongThreeEvolution
open LongThreeInitial (columns cframe normals Prepared)
open LongThreeNormalize (form mixed)
open LongSurfaceRealization (append append_dot ex et normal normal_dot)
open LongSurfaceCK (D dx dt dirA linear_dir)
open Schlafli.DirectionalJetWords (dir dir_congr swap)
open scoped ContDiff Topology

variable {m : ℕ}

def lift (n : ℕ) : Vec n →L[ℝ] Vec (n+1) := (append n).comp ((ContinuousLinearMap.id ℝ _).prod 0)
theorem lift_eq {n : ℕ} (x : Vec n) : lift n x = append n (x,0) := rfl
def tangent (m : ℕ) (i : I) : Vec (m+3) := lift (m+2) (![ex m,et m] i)
def transverse (m : ℕ) := append (m+2) (0,1)
def normal3 (b : Vec m) := lift (m+2) (normal b)

private def firstCol (i : I) : Fin 5 := ![0,1] i
private def secondCol (i j : I) : Fin 5 := (![![2,3],![3,4]] i) j

private theorem first_column (F : D → Vec (m+2)) (p : D) (i : I) :
    dir (axis i) F p = fun k => columns F p k (firstCol i) := by fin_cases i <;> rfl
private theorem second_column (F : D → Vec (m+2)) {p : D} (a : AnalyticAt ℝ F p) (i j : I) :
    dir (axis i) (dir (axis j) F) p = fun k => columns F p k (secondCol i j) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact swap a.contDiffAt dt dx
  · rfl

structure Data (g : Ambient) (B K L P Q : Vec m) (f v : D → Vec (m+3)) : Prop where
  fa : AnalyticAt ℝ f 0
  va : AnalyticAt ℝ v 0
  zero : f 0 = 0
  space : ∀ i, dir (axis i) f 0 = tangent m i
  time : v 0 = transverse m
  space2 : ∀ i j, dir (axis i) (dir (axis j) f) 0 = normal3 (form B K L i j)
  mixed2 : ∀ i, dir (axis i) v 0 = normal3 (mixed P Q i)
  metric : ∀ᶠ x in 𝓝 0, Initial g f v x

theorem from_prepared (g : Ambient) (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (B K L P Q : Vec m) (data : Prepared g.slice g.data (LongThreeMetric.trace g.transverse) B K L P Q) :
    ∃ f v : D → Vec (m+3), Data g B K L P Q f v := by
  obtain ⟨U,F,V,r,ho,z,fa,va,ra,_,iso,f₀,cols,v₀,r₀,dv₀,dv₁,dr,rows⟩ := data
  let f := fun x => lift (m+2) (F x)
  let v := fun x => append (m+2) (V x,r x)
  have d (i) (x) (hx : x ∈ U) : dir (axis i) f x = lift (m+2) (dir (axis i) F x) :=
    linear_dir _ (fa x hx).differentiableAt _
  have dd (i j) (x) (hx : x ∈ U) : dir (axis i) (dir (axis j) f) x =
      lift (m+2) (dir (axis i) (dir (axis j) F) x) :=
    (dir_congr ho (d j) (axis i) hx).trans (linear_dir _ (dirA (fa x hx) (axis j)).differentiableAt _)
  have rder (i) : dir (axis i) r 0 = 0 := by simp [dir,dr]
  have vder (i) : dir (axis i) v 0 = append (m+2) (dir (axis i) V 0,dir (axis i) r 0) := by
    have h := (va 0 z).differentiableAt.hasFDerivAt.prodMk (ra 0 z).differentiableAt.hasFDerivAt
    exact (linear_dir (append (m+2)) h.differentiableAt (axis i)).trans
      (congrArg (append (m+2)) (congrArg (fun A : D →L[ℝ] Vec (m+2) × ℝ => A (axis i)) h.fderiv))
  refine ⟨f,v,((lift _).analyticAt _).comp (fa 0 z),((append _).analyticAt _).comp ((va 0 z).prod (ra 0 z)),
    by simp [f,f₀],?_,by simp [v,v₀,r₀,transverse],?_,?_,?_⟩
  · intro i
    rw [d i 0 z,first_column F 0 i,cols]
    fin_cases i <;> rfl
  · intro i j
    rw [dd i j 0 z,second_column F (fa 0 z) i j,cols]
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    rw [vder,rder]
    fin_cases i
    · exact congrArg (fun u => append (m+2) (u,0)) dv₀
    · exact congrArg (fun u => append (m+2) (u,0)) dv₁
  · filter_upwards [ho.mem_nhds z] with x hx
    have H := rows x hx
    have pair1 (i : I) : dir (axis i) F x ⬝ᵥ V x = g.mixed i (x,0) := by
      rw [first_column F x i]
      fin_cases i
      · exact congrFun H.1 0
      · exact congrFun H.1 1
    have pair2 (i j : I) : dir (axis i) (dir (axis j) F) x ⬝ᵥ V x = g.gamma i j (x,0) := by
      rw [second_column F (fa x hx) i j]
      fin_cases i <;> fin_cases j
      · exact congrFun H.1 2
      · exact congrFun H.1 3
      · exact (congrFun H.1 3).trans (congrFun (gamma_sym g sym 0 1) (x,0))
      · exact congrFun H.1 4
    have tan (i j : I) : dir (axis i) F x ⬝ᵥ dir (axis j) F x = g.tangent i j (x,0) := by
      have H := iso x hx
      fin_cases i <;> fin_cases j
      · exact H.1
      · exact H.2.1
      · exact (dotProduct_comm (dir dt F x) (dir dx F x)).trans (H.2.1.trans (congrFun (sym 0 1) (x,0)))
      · exact H.2.2
    refine ⟨?_,?_,?_,?_⟩
    · simpa [v,append_dot,pow_two,LongThreeMetric.trace] using H.2.2
    · intro i
      rw [d i x hx,lift_eq]
      simpa [v,append_dot] using pair1 i
    · intro i j
      simpa only [d _ x hx,lift_eq,append_dot,zero_mul,add_zero] using tan i j
    · intro i j
      rw [dd i j x hx,lift_eq]
      simpa [v,append_dot] using pair2 i j

/-- If the three tangential Hessians are independent in the normal
space, the actual six columns of the initial Cauchy equation are independent. -/
theorem center_regular (g : Ambient) (B K L P Q : Vec m) {f v : D → Vec (m+3)}
    (data : Data g B K L P Q f v) (rank : Function.Injective (normals B K L).mulVec) :
    (gram (frame (sliceJet f v 0))).det ≠ 0 := by
  let pull (x : Vec 6) := (![x 0,x 1,x 3,x 4,x 5] : Vec 5)
  let A := frame (sliceJet f v 0)
  have last (x : Vec 6) : A.mulVec x (Fin.last (m+2)) = x 2 := by
    simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,frame,sliceJet,data.space,data.time,data.space2,
      tangent,transverse,normal3,lift_eq]
  have first (x : Vec 6) (i : Fin (m+2)) : A.mulVec x i.castSucc = (cframe B K L).mulVec (pull x) i := by
    simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,frame,sliceJet,data.space,data.time,data.space2,
      tangent,transverse,normal3,lift_eq,cframe,pull,form]
  apply regular
  intro x y h
  have vel := (last x).symm.trans ((congrFun h (Fin.last (m+2))).trans (last y))
  have eq := LongThreeInitial.rank_five B K L rank
    (funext fun i => (first x i).symm.trans ((congrFun h i.castSucc).trans (first y i)))
  funext i
  fin_cases i
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact vel
  · exact congrFun eq 2
  · exact congrFun eq 3
  · exact congrFun eq 4

end
end Conformal49.LongThreeSurfaceData
