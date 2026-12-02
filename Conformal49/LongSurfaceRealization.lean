import Conformal49.LongSurfaceEvolution
import Conformal49.LongCurveEmbedding

/-! Prescribed centre jets and the metric on an actual open surface.
The ambient coordinates are ordered as m normal directions followed by
the spatial tangent and the time tangent. -/
namespace Conformal49.LongSurfaceRealization
noncomputable section
open Filter Set Schlafli.DirectionalJetWords LongSurfaceCK LongGram LongSurfaceEvolution
open scoped ContDiff Topology
variable {m : ℕ}

def append (n : ℕ) : (Vec n × ℝ) →L[ℝ] Vec (n+1) :=
  ContinuousLinearMap.pi fun i => Fin.lastCases (ContinuousLinearMap.snd ℝ _ _)
    (fun j => (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ _ _)) i

def coords (m : ℕ) : LongCurve.V m →L[ℝ] Vec (m+1) := ContinuousLinearMap.pi LongSurfaceData.coord

def into (m : ℕ) : LongCurve.V m →L[ℝ] Vec (m+2) :=
  (append (m+1)).comp ((coords m).prod 0)

def ex (m : ℕ) := into m (1,0)
def et (m : ℕ) := append (m+1) (0,1)
def normal (b : Vec m) := into m (0,b)

@[simp] theorem append_cast (x : Vec m × ℝ) (i : Fin m) :
    append m x i.castSucc = x.1 i := by simp [append]
@[simp] theorem append_last (x : Vec m × ℝ) : append m x (Fin.last m) = x.2 := by simp [append]
@[simp] theorem coord_cast (x : LongCurve.V m) (i : Fin m) :
    coords m x i.castSucc = x.2 i := by simp [coords,LongSurfaceData.coord]
@[simp] theorem coord_last (x : LongCurve.V m) : coords m x (Fin.last m) = x.1 := by
  simp [coords,LongSurfaceData.coord]

theorem into_eq (x : LongCurve.V m) : into m x = append (m+1) (coords m x,0) := rfl

theorem append_dot (v w : Vec m) (r s : ℝ) :
    append m (v,r) ⬝ᵥ append m (w,s) = v ⬝ᵥ w + r*s := by
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [append_cast,append_last]
  rfl

theorem normal_dot (v w : Vec m) : normal v ⬝ᵥ normal w = v ⬝ᵥ w := by
  simp [normal,into_eq,append_dot,dotProduct,Fin.sum_univ_castSucc]

theorem center_rank (B : Vec m) (h : B ≠ 0) (q : Jet (Vec (m+2)))
    (p : q.1.2.1 = ex m) (v : q.1.2.2 = et m) (b : q.2.1 = normal B) :
    (gram (frame q)).det ≠ 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  change B k ≠ 0 at hk
  apply regular
  intro x y eqn
  have t := congrFun eqn (Fin.last (m+1))
  have s := congrFun eqn (Fin.last m).castSucc
  have n := congrFun eqn k.castSucc.castSucc
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,frame,p,v,b,ex,et,normal,into_eq] at t s n
  funext i
  fin_cases i
  · exact s
  · exact t
  · exact n.resolve_right hk

structure Line (g : Metric) (B K : Vec m) (f v : ℝ → Vec (m+2)) : Prop where
  fa : AnalyticAt ℝ f 0
  va : AnalyticAt ℝ v 0
  zero : f 0 = 0
  space : deriv f 0 = ex m
  time : v 0 = et m
  space2 : deriv (deriv f) 0 = normal B
  mixed : deriv v 0 = normal K
  metric : ∀ᶠ x in 𝓝 0, initial g f v x

/-- Place the constructed initial curve and transverse velocity in the
same ambient space. Their actual derivatives give all initial pairings. -/
theorem line_data (g : Metric) (B K : Vec m)
    (data : LongSurfaceData.InitialLine (fun x => g.xx (x,0)) (fun x => g.xt (x,0))
      (fun x => g.tt (x,0)) (fun x => g.gamma (x,0)) B K) :
    ∃ f v : ℝ → Vec (m+2), Line g B K f v := by
  obtain ⟨U,F,v,r,op,z,fa,va,ra,F₀,dF,ddF,v₀,r₀,dv,dr,rows⟩ := data
  let f := fun x => into m (F x)
  let V := fun x => append (m+1) (v x,r x)
  have style (x) (hx : x ∈ U) : deriv f x = into m (deriv F x) :=
    ((into m).hasFDerivAt.comp_hasDerivAt x (fa x hx).differentiableAt.hasDerivAt).deriv
  have second (x) (hx : x ∈ U) : deriv (deriv f) x = into m (deriv (deriv F) x) := by
    have ev : deriv f =ᶠ[𝓝 x] fun y => into m (deriv F y) := by
      filter_upwards [op.mem_nhds hx] with y hy using style y hy
    exact ev.deriv_eq.trans
      (((into m).hasFDerivAt.comp_hasDerivAt x (fa x hx).deriv.differentiableAt.hasDerivAt).deriv)
  have dv' : HasDerivAt v (coords m (0,K)) 0 := hasDerivAt_pi.mpr dv
  have dV : HasDerivAt V (append (m+1) (coords m (0,K),0)) 0 :=
    (append (m+1)).hasFDerivAt.comp_hasDerivAt 0 (dv'.prodMk dr)
  refine ⟨f,V,⟨((into m).analyticAt _).comp (fa 0 z),
    ((append (m+1)).analyticAt _).comp ((va 0 z).prod (ra 0 z)),?_,?_,?_,?_,dV.deriv,?_⟩⟩
  · simp [f,F₀]
  · rw [style 0 z,dF.deriv]; rfl
  · simp [V,v₀,r₀,et]
  · rw [second 0 z,ddF.deriv]; rfl
  · filter_upwards [op.mem_nhds z] with x hx
    obtain ⟨a,c,G,_,t⟩ := rows x hx
    unfold initial
    rw [style x hx,second x hx]
    simp only [V,into_eq,append_dot,zero_mul,add_zero]
    refine ⟨?_,c,?_,G⟩
    · simpa [dotProduct,Fin.sum_univ_castSucc,LongCurve.speedSq,pow_two,add_comm] using a
    · simpa [dotProduct,pow_two] using t

theorem differential_injective {G : D → Vec (m+2)} (hx : dir dx G 0 = ex m) (ht : dir dt G 0 = et m) :
    Function.Injective (fderiv ℝ G 0) := by
  let L := fderiv ℝ G 0
  have expand (x : D) : L x = x.1 • ex m + x.2 • et m := by
    have decompose : x.1 • dx + x.2 • dt = x := by ext <;> simp [dx,dt]
    calc
      L x = L (x.1 • dx + x.2 • dt) := congrArg L decompose.symm
      _ = _ := by rw [map_add,map_smul,map_smul]; change _ • dir dx G 0 + _ • dir dt G 0 = _; rw [hx,ht]
  intro x y h
  change L x = L y at h
  rw [expand x,expand y] at h
  apply Prod.ext
  · simpa [ex,et,into_eq] using congrFun h (Fin.last m).castSucc
  · simpa [ex,et,into_eq] using congrFun h (Fin.last (m+1))

/-- The normalized metric and Gauss identity make the prescribed normal
acceleration satisfy all three Gram constraints at the initial jet. -/
theorem fixes_at_origin {g : Metric} {B K L : Vec m} {f v : ℝ → Vec (m+2)}
    (h : Line g B K f v) (dxt : dir dt g.xt 0 = 0)
    (dxx : dir dx g.tt 0 = 0) (dtt : dir dt g.tt 0 = 0)
    (gauss : g.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K) :
    rhs g (normal L) (initialJet f v) = normal L := by
  apply fixes
  funext i
  fin_cases i
  · change deriv f 0 ⬝ᵥ normal L = dir dt g.xt 0 - dir dx g.tt 0/2
    simp [h.space,ex,normal,into_eq,append_dot,dotProduct,Fin.sum_univ_castSucc,dxt,dxx]
  · change v 0 ⬝ᵥ normal L = dir dt g.tt 0 / 2
    rw [h.time,et,normal,into_eq,append_dot,dtt]
    simp
  · change deriv (deriv f) 0 ⬝ᵥ normal L = deriv v 0 ⬝ᵥ deriv v 0 + g.curvature 0
    rw [h.space2,h.mixed,normal_dot,normal_dot,gauss]
    ring

/-- Analytic embedding and its entire prescribed two-jet at the centre. -/
def Realized (g : Metric) (B K L : Vec m) : Prop :=
  ∃ (U : Set D) (G : D → Vec (m+2)), IsOpen U ∧ 0 ∈ U ∧ AnalyticOnNhd ℝ G U ∧
    Topology.IsEmbedding (fun p : U => G p.val) ∧ (∀ z ∈ U, isometry g G z) ∧
    G 0 = 0 ∧ dir dx G 0 = ex m ∧ dir dt G 0 = et m ∧
    dir dx (dir dx G) 0 = normal B ∧ dir dx (dir dt G) 0 = normal K ∧
    dir dt (dir dt G) 0 = normal L

theorem realize_line (ck : NormalCK (Vec (m+2))) (g : Metric) (B K L : Vec m)
    (hn : B ≠ 0) (ha : g.analytic 0)
    (dxt : dir dt g.xt 0 = 0) (dxx : dir dx g.tt 0 = 0) (dtt : dir dt g.tt 0 = 0)
    (gauss : g.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K)
    (data : LongSurfaceData.InitialLine (fun x => g.xx (x,0)) (fun x => g.xt (x,0))
      (fun x => g.tt (x,0)) (fun x => g.gamma (x,0)) B K) : Realized g B K L := by
  obtain ⟨f,v,H⟩ := line_data g B K data
  have rk := center_rank B hn (initialJet f v) H.space H.time H.space2
  obtain ⟨S,T,G,hs,x,ht,t,ga,pos,vel,met,acc⟩ := solve ck g (normal L) f v ha H.fa H.va rk H.metric
  have center : (0 : D) ∈ S ×ˢ T := ⟨x,t⟩
  have jet₀ : jet G 0 = initialJet f v := trace_jet hs t ga pos vel x
  have hx : dir dx G 0 = ex m := (congrArg (fun q : Jet (Vec (m+2)) => q.1.2.1) jet₀).trans H.space
  have hv : dir dt G 0 = et m := (vel 0 x).trans H.time
  have smooth : ContDiffOn ℝ Schlafli.CoordinateTransfer.smoothOrder G (S ×ˢ T) :=
    fun z hz => (ga z hz).contDiffAt.contDiffWithinAt
  obtain ⟨U,sub,op,z,emb⟩ := Schlafli.FourConformalLocal.embedding_near (hs.prod ht) center smooth
    (differential_injective hx hv)
  exact ⟨U,G,op,z,fun p hp => ga p (sub hp),emb,fun p hp => met p (sub hp),
    (pos 0 x).trans H.zero,hx,hv,(congrArg (fun q : Jet (Vec (m+2)) => q.2.1) jet₀).trans H.space2,
    (congrArg (fun q : Jet (Vec (m+2)) => q.2.2) jet₀).trans H.mixed,
    acc.trans (fixes_at_origin H dxt dxx dtt gauss)⟩

end
end Conformal49.LongSurfaceRealization
