import Conformal49.LongSurfaceCoordinates

/-! Start the next induction step with the prescribed-jet surface. The
five Gram rows and each mixed jet are obtained from the actual map. -/
namespace Conformal49.LongThreeInitial
noncomputable section
open Set Filter Schlafli.DirectionalJetWords LongGram LongSurfaceCK
open LongSurfaceEvolution LongSurfaceRealization LongCauchyData
open scoped ContDiff Topology

variable {m : ℕ}

def normals (B K L : Vec m) : Frame m 3 := fun i => ![B i,K i,L i]
def columns (F : D → Vec (m+2)) (p : D) : Frame (m+2) 5 := fun i =>
  ![dir dx F p i,dir dt F p i,dir dx (dir dx F) p i,
    dir dx (dir dt F) p i,dir dt (dir dt F) p i]
def cframe (B K L : Vec m) : Frame (m+2) 5 := fun i =>
  ![ex m i,et m i,normal B i,normal K i,normal L i]
def lin (a b : ℝ) : D →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
def velocityDerivative (P Q : Vec m) (i : Fin (m+2)) := lin (normal P i) (normal Q i)
def dataDerivative (B K L P Q : Vec m) : Fin 5 → D →L[ℝ] ℝ :=
  ![0,0,lin (B ⬝ᵥ P) (B ⬝ᵥ Q),lin (K ⬝ᵥ P) (K ⬝ᵥ Q),lin (L ⬝ᵥ P) (L ⬝ᵥ Q)]

private theorem nonzero_first (B K L : Vec m) (rank : Function.Injective (normals B K L).mulVec) : B ≠ 0 := by
  intro h
  have e : (normals B K L).mulVec (![1,0,0] : Vec 3) = (normals B K L).mulVec 0 := by
    funext i
    simp [normals,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h]
  have := congrFun (rank e) 0
  norm_num at this

theorem rank_five (B K L : Vec m) (rank : Function.Injective (normals B K L).mulVec) :
    Function.Injective (cframe B K L).mulVec := by
  intro x y h
  have t := congrFun h (Fin.last (m+1))
  have s := congrFun h (Fin.last m).castSucc
  simp [cframe,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ex,et,normal,into_eq] at s t
  let n (v : Vec 5) := (![v 2,v 3,v 4] : Vec 3)
  have same : (normals B K L).mulVec (n x) = (normals B K L).mulVec (n y) := by
    funext i
    have hi := congrFun h i.castSucc.castSucc
    simpa [cframe,normals,n,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ex,et,normal,into_eq] using hi
  have eq := rank same
  funext i
  fin_cases i
  · exact s
  · exact t
  · exact congrFun eq 0
  · exact congrFun eq 1
  · exact congrFun eq 2

private theorem ex_orthogonal (P : Vec m) : ex m ⬝ᵥ normal P = 0 := by
  change into m (1,0) ⬝ᵥ into m (0,P) = 0
  simp [into_eq,append_dot,dotProduct,Fin.sum_univ_castSucc]

private theorem et_orthogonal (P : Vec m) : et m ⬝ᵥ normal P = 0 := by
  rw [et,normal,into_eq,append_dot]
  simp

private theorem contract_lin (A : Frame (m+2) 5) (j : Fin 5) (P Q : Vec m) :
    contract A (velocityDerivative P Q) j =
      lin ((fun i => A i j) ⬝ᵥ normal P) ((fun i => A i j) ⬝ᵥ normal Q) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [contract,velocityDerivative,lin,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul]
  simp only [mul_add,Finset.sum_add_distrib,dotProduct,Finset.sum_mul,mul_assoc]

theorem contract_center (B K L P Q : Vec m) (j : Fin 5) :
    contract (cframe B K L) (velocityDerivative P Q) j = dataDerivative B K L P Q j := by
  rw [contract_lin]
  fin_cases j
  · change lin (ex m ⬝ᵥ _) (ex m ⬝ᵥ _) = 0
    simp [ex_orthogonal,lin]
  · change lin (et m ⬝ᵥ _) (et m ⬝ᵥ _) = 0
    simp [et_orthogonal,lin]
  · change lin (normal B ⬝ᵥ _) (normal B ⬝ᵥ _) = _
    rw [normal_dot,normal_dot]; rfl
  · change lin (normal K ⬝ᵥ _) (normal K ⬝ᵥ _) = _
    rw [normal_dot,normal_dot]; rfl
  · change lin (normal L ⬝ᵥ _) (normal L ⬝ᵥ _) = _
    rw [normal_dot,normal_dot]; rfl

/-- The Cauchy surface and transverse velocity satisfy the six metric
and Christoffel pairings at every point of one open surface patch.
Their central derivatives give the specified mixed jets in both directions. -/
def Prepared (g : Metric) (b : D → Vec 5) (h : D → ℝ) (B K L P Q : Vec m) : Prop :=
  ∃ (U : Set D) (F V : D → Vec (m+2)) (r : D → ℝ), IsOpen U ∧ 0 ∈ U ∧
    AnalyticOnNhd ℝ F U ∧ AnalyticOnNhd ℝ V U ∧ AnalyticOnNhd ℝ r U ∧
    Topology.IsEmbedding (fun p : U => F p.val) ∧ (∀ p ∈ U, isometry g F p) ∧
    F 0 = 0 ∧ columns F 0 = cframe B K L ∧ V 0 = 0 ∧ r 0 = 1 ∧
    dir dx V 0 = normal P ∧ dir dt V 0 = normal Q ∧ fderiv ℝ r 0 = 0 ∧
    ∀ p ∈ U, (columns F p).transpose.mulVec (V p) = b p ∧ 0 < r p ∧
      V p ⬝ᵥ V p + (r p)^2 = h p

theorem prepare (g : Metric) (b : D → Vec 5) (h : D → ℝ) (B K L P Q : Vec m)
    (surface : Realized g B K L) (rank : Function.Injective (normals B K L).mulVec)
    (ba : AnalyticAt ℝ b 0) (bz : b 0 = 0)
    (db : ∀ j, HasFDerivAt (fun z => b z j) (dataDerivative B K L P Q j) 0)
    (ha : AnalyticAt ℝ h 0) (hz : h 0 = 1) (dh : fderiv ℝ h 0 = 0) :
    Prepared g b h B K L P Q := by
  obtain ⟨S,F,os,sz,fa,emb,iso,f₀,fx,ft,fxx,fxt,ftt⟩ := surface
  have at₀ := fa 0 sz
  have jets : columns F 0 = cframe B K L := by ext i j; fin_cases j <;> simp [columns,cframe,fx,ft,fxx,fxt,ftt]
  have matA (i : Fin (m+2)) (j : Fin 5) : AnalyticAt ℝ (fun z => columns F z i j) 0 := by
    fin_cases j
    · exact analyticAt_pi_iff.mp (dirA at₀ dx) i
    · exact analyticAt_pi_iff.mp (dirA at₀ dt) i
    · exact analyticAt_pi_iff.mp (dirA (dirA at₀ dx) dx) i
    · exact analyticAt_pi_iff.mp (dirA (dirA at₀ dt) dx) i
    · exact analyticAt_pi_iff.mp (dirA (dirA at₀ dt) dt) i
  have hd (j : Fin 5) : HasFDerivAt (fun z => b z j)
      (contract (columns F 0) (velocityDerivative P Q) j) 0 := by
    rw [jets,contract_center]
    exact db j
  obtain ⟨I,V,r,oi,iz,va,ra,v₀,r₀,dv,dr,rows⟩ :=
    velocity (columns F) b h (velocityDerivative P Q) matA (jets.symm ▸ rank_five B K L rank)
      ba bz hd ha hz (dh ▸ ha.differentiableAt.hasFDerivAt)
  have vA := va 0 iz
  have Wder (a : D) (i : Fin (m+2)) : dir a V 0 i = velocityDerivative P Q i a := by
    let proj := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (m+2) => ℝ) i
    calc
      _ = dir a (fun z => V z i) 0 := (linear_dir proj vA.differentiableAt a).symm
      _ = _ := congrArg (fun M : D →L[ℝ] ℝ => M a) (dv i).fderiv
  let U := S ∩ I
  have restriction : Topology.IsEmbedding (fun p : U => (⟨p.val,p.property.1⟩ : S)) :=
    Topology.IsEmbedding.inclusion (show U ⊆ S from Set.inter_subset_left)
  refine ⟨U,F,V,r,os.inter oi,⟨sz,iz⟩,fun z hz => fa z hz.1,fun z hz => va z hz.2,
    fun z hz => ra z hz.2,emb.comp restriction,fun z hz => iso z hz.1,f₀,jets,v₀,r₀,?_,?_,dr.fderiv,?_⟩
  · funext i
    simpa [velocityDerivative,lin,dx] using Wder dx i
  · funext i
    simpa [velocityDerivative,lin,dt] using Wder dt i
  · intro z hy
    simpa [dotProduct,pow_two] using rows z hy.2

/-- The position on the initial surface is built from the metric by the
preceding two-dimensional theorem. No embedding or frame is an input. -/
theorem prepare_from_metric (ck : FirstOrder (State (Vec (m+2)))) (g : Metric)
    (b : D → Vec 5) (h : D → ℝ) (B K L P Q : Vec m)
    (rank : Function.Injective (normals B K L).mulVec)
    (ga : g.analytic 0) (xx : g.xx 0 = 1) (xt : g.xt 0 = 0) (tt : g.tt 0 = 1)
    (dxx : fderiv ℝ g.xx 0 = 0) (dxt : fderiv ℝ g.xt 0 = 0) (dtt : fderiv ℝ g.tt 0 = 0)
    (gauss : g.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K) (ba : AnalyticAt ℝ b 0) (bz : b 0 = 0)
    (db : ∀ j, HasFDerivAt (fun z => b z j) (dataDerivative B K L P Q j) 0)
    (ha : AnalyticAt ℝ h 0) (hz : h 0 = 1) (dh : fderiv ℝ h 0 = 0) :
    Prepared g b h B K L P Q :=
  prepare g b h B K L P Q (LongSurfaceCoordinates.surface ck g B K L (nonzero_first B K L rank)
    ga xx xt tt dxx dxt dtt gauss) rank ba bz db ha hz dh

end
end Conformal49.LongThreeInitial
