import Conformal49.LongThreeSurfaceData

namespace Conformal49.LongThreeRealization
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeCK LongThreeEquation LongThreeEvolution
open LongThreeNormalize (form mixed)
open LongThreeInitial (normals Prepared)
open LongThreeSurfaceData (Data tangent transverse normal3 lift_eq)
open LongSurfaceRealization (ex et normal into_eq append_dot normal_dot)
open LongSurfaceCK (D dx dt)
open Schlafli.DirectionalJetWords (dir)
open scoped ContDiff Topology

variable {m : ℕ}

/-- The Gauss rows with two copies of the third direction. -/
def NormalGauss (g : Ambient) (B K L P Q R : Vec m) : Prop :=
  ∀ i j, curvature g i j 0 = form B K L i j ⬝ᵥ R - mixed P Q i ⬝ᵥ mixed P Q j

theorem tangent_normal (R : Vec m) (i : I) : tangent m i ⬝ᵥ normal3 R = 0 := by
  fin_cases i <;> simp [tangent,normal3,lift_eq,append_dot,ex,et,normal,into_eq,dotProduct,Fin.sum_univ_castSucc]
theorem normal3_dot (P Q : Vec m) : normal3 P ⬝ᵥ normal3 Q = P ⬝ᵥ Q := by
  simp [normal3,lift_eq,append_dot,normal_dot]

theorem fixes_at_origin {g : Ambient} (h : Normalized g) (B K L P Q R : Vec m)
    {f v : D → Vec (m+3)} (data : Data g B K L P Q f v) (gauss : NormalGauss g B K L P Q R) :
    rhs g (normal3 R) (sliceJet f v 0) = normal3 R := by
  apply fixes
  have first (i) : dir (axis i) f 0 ⬝ᵥ normal3 R = mixValue g i 0 := by
    rw [data.space,tangent_normal]
    simp [mixValue,dir,h.mixedD,h.transverseD]
  have centerT : v 0 ⬝ᵥ normal3 R = dir t g.transverse 0 / 2 := by
    rw [data.time]
    simp [transverse,normal3,lift_eq,append_dot,dir,h.transverseD]
  have second (i j) : dir (axis i) (dir (axis j) f) 0 ⬝ᵥ normal3 R = secondValue g i j (sliceJet f v 0) := by
    change _ = dir (axis i) v 0 ⬝ᵥ dir (axis j) v 0 + curvature g i j 0
    rw [data.space2,data.mixed2,data.mixed2,normal3_dot,normal3_dot,gauss]
    ring
  funext j
  fin_cases j
  · exact first 0
  · exact first 1
  · exact centerT
  · exact second 0 0
  · exact second 0 1
  · exact second 1 1

theorem differential_injective {G : Z → Vec (m+3)} (hx : ∀ i, dir (sp i) G 0 = tangent m i)
    (ht : dir t G 0 = transverse m) : Function.Injective (fderiv ℝ G 0) := by
  let A := fderiv ℝ G 0
  have expand (x : Z) : A x = x.1.1 • tangent m 0 + x.1.2 • tangent m 1 + x.2 • transverse m := by
    have e : x.1.1 • sp 0 + x.1.2 • sp 1 + x.2 • t = x := by ext <;> simp [sp,t,axis,dx,dt]
    calc
      A x = A (x.1.1 • sp 0 + x.1.2 • sp 1 + x.2 • t) := congrArg A e.symm
      _ = _ := by
        simp only [map_add,map_smul]
        change _ • dir (sp 0) G 0 + _ • dir (sp 1) G 0 + _ • dir t G 0 = _
        rw [hx,hx,ht]
  intro x y h
  change A x = A y at h
  rw [expand x,expand y] at h
  apply Prod.ext
  · apply Prod.ext
    · simpa [tangent,transverse,lift_eq,ex,et,into_eq] using congrFun h (Fin.last m).castSucc.castSucc
    · simpa [tangent,transverse,lift_eq,ex,et,into_eq] using congrFun h (Fin.last (m+1)).castSucc
  · simpa [tangent,transverse,lift_eq] using congrFun h (Fin.last (m+2))

/-- A single analytic local embedding, with the prescribed metric throughout
its domain and the full prescribed two-jet at the centre. -/
def Realized (g : Ambient) (B K L P Q R : Vec m) : Prop :=
  ∃ (U : Set Z) (G : Z → Vec (m+3)), IsOpen U ∧ 0 ∈ U ∧ AnalyticOnNhd ℝ G U ∧
    Topology.IsEmbedding (fun p : U => G p.val) ∧ (∀ z ∈ U, IsometryAt g G z) ∧
    G 0 = 0 ∧ (∀ i, dir (sp i) G 0 = tangent m i) ∧ dir t G 0 = transverse m ∧
    (∀ i j, dir (sp i) (dir (sp j) G) 0 = normal3 (form B K L i j)) ∧
    (∀ i, dir (sp i) (dir t G) 0 = normal3 (mixed P Q i)) ∧ dir t (dir t G) 0 = normal3 R

theorem realize_prepared (ck : NormalCK (Vec (m+3))) (g : Ambient) (h : Normalized g)
    (sym : ∀ i j, g.tangent i j = g.tangent j i) (B K L P Q R : Vec m)
    (rank : Function.Injective (normals B K L).mulVec) (gauss : NormalGauss g B K L P Q R)
    (prep : Prepared g.slice g.data (LongThreeMetric.trace g.transverse) B K L P Q) :
    Realized g B K L P Q R := by
  obtain ⟨f,v,data⟩ := LongThreeSurfaceData.from_prepared g sym B K L P Q prep
  have rk := LongThreeSurfaceData.center_regular g B K L P Q data rank
  obtain ⟨S,T,G,hs,s₀,ht,t₀,ga,tr,vel,met,acc⟩ := solve ck g sym (normal3 R) f v
    (analytic_normalized h) data.fa data.va rk data.metric
  have center : (0 : Z) ∈ S ×ˢ T := ⟨s₀,t₀⟩
  have j₀ : jet G 0 = sliceJet f v 0 := trace_jet hs t₀ ga tr vel s₀
  have tx (i) : dir (sp i) G 0 = tangent m i :=
    (congrArg (fun q : Jet (Vec (m+3)) => q.1.2.1 i) j₀).trans (data.space i)
  have tt : dir t G 0 = transverse m := (vel 0 s₀).trans data.time
  have smooth : ContDiffOn ℝ Schlafli.CoordinateTransfer.smoothOrder G (S ×ˢ T) :=
    fun p hp => (ga p hp).contDiffAt.contDiffWithinAt
  obtain ⟨U,sub,op,z,embed⟩ := Schlafli.FourConformalLocal.embedding_near (hs.prod ht) center smooth
    (differential_injective tx tt)
  exact ⟨U,G,op,z,fun p hp => ga p (sub hp),embed,fun p hp => met p (sub hp),(tr 0 s₀).trans data.zero,
    tx,tt,fun i j => (congrArg (fun q : Jet (Vec (m+3)) => q.2.1 i j) j₀).trans (data.space2 i j),
    fun i => (congrArg (fun q : Jet (Vec (m+3)) => q.2.2 i) j₀).trans (data.mixed2 i),
    acc.trans (fixes_at_origin h B K L P Q R data gauss)⟩

end
end Conformal49.LongThreeRealization
