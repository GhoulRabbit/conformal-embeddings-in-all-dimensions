import Conformal49.LongThreeCK

namespace Conformal49.LongThreeCK
noncomputable section
open Set Filter LongThreeMetric
open LongSurfaceCK (D dx dt)
open Schlafli.DirectionalJetWords (dir)
open scoped Topology ContDiff

theorem dir_comp_linear {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : E →L[ℝ] H) {f : H → W} {x : E} (hf : DifferentiableAt ℝ f (L x)) (a : E) :
    dir a (f ∘ L) x = dir (L a) f (L x) := by
  unfold dir
  rw [fderiv_comp _ hf L.differentiableAt,L.fderiv]
  rfl

private def readPlane : CKProlongation.X 2 →L[ℝ] D :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) 0).prod
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) 1)
private def writePlane : D →L[ℝ] CKProlongation.X 2 :=
  ContinuousLinearMap.pi (![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ])

private theorem read_axis (i : I) : readPlane (Pi.single i 1) = axis i := by
  fin_cases i <;> ext <;> simp [readPlane,axis,dx,dt,Pi.single_apply]
private theorem write_axis (i : I) : writePlane (axis i) = Pi.single i 1 := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [writePlane,axis,dx,dt,Pi.single_apply]

/-- The sole analytic premise is the same zero-data quasilinear theorem
used by the lower-dimensional surface and the four-dimensional evolution. -/
theorem first_of_zero_data {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ck : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 W)) : FirstOrder W := by
  intro R f hf hr
  let toZ := readPlane.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let fromZ := writePlane.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let read (q : CKProlongation.Data 2 W) : Args W := (toZ q.1,q.2)
  let init := f ∘ readPlane
  have atzero : AnalyticAt ℝ f (readPlane 0) := by simpa using hf
  have ia := atzero.comp (readPlane.analyticAt 0)
  let b : CKProlongation.Data 2 W := ((0,0),CKProlongation.initial init 0)
  have bp : read b = (0,f 0,fun i => dir (axis i) f 0) := by
    refine Prod.ext (map_zero _) (Prod.ext (congrArg f readPlane.map_zero) (funext fun i => ?_))
    change dir (Pi.single i 1) (f ∘ readPlane) 0 = _
    rw [dir_comp_linear readPlane atzero.differentiableAt,read_axis,readPlane.map_zero]
  have A : ContDiffAt ℝ ω (id : CKProlongation.Data 2 W → CKProlongation.Data 2 W) b := contDiffAt_id
  have ra : AnalyticAt ℝ read b := ((toZ.analyticAt _).comp A.fst.analyticAt).prod A.snd.analyticAt
  have rightA : AnalyticAt ℝ (R ∘ read) b := (show AnalyticAt ℝ R (read b) from bp.symm ▸ hr).comp ra
  obtain ⟨S,T,u,hs,s₀,ht,t₀,conn,ua,tr,evol⟩ := CKProlongation.nonlinear_of_zero_data ck
    (R ∘ read) init 0 ia rightA
  let U := writePlane ⁻¹' S
  have uz : 0 ∈ U := show writePlane 0 ∈ S from writePlane.map_zero.symm ▸ s₀
  have inv (p : Z) : toZ (fromZ p) = p := rfl
  have vertical : fromZ t = CKProlongation.et := by
    apply Prod.ext
    · exact writePlane.map_zero
    · rfl
  have horiz (i : I) : fromZ (sp i) = CKProlongation.ex i := Prod.ext (write_axis i) rfl
  have inside {p : Z} (hp : p ∈ U ×ˢ T) : fromZ p ∈ S ×ˢ T := ⟨hp.1,hp.2⟩
  refine ⟨U,T,u ∘ fromZ,hs.preimage writePlane.continuous,uz,ht,t₀,conn,
    fun p hp => (ua _ (inside hp)).comp (fromZ.analyticAt _),fun x hx => tr (writePlane x) hx,?_⟩
  intro p hp
  have rule := dir_comp_linear fromZ (ua _ (inside hp)).differentiableAt
  have grad : (fun i => dir (sp i) (u ∘ fromZ) p) = fun i => dir (CKProlongation.ex i) u (fromZ p) := by
    funext i
    rw [rule,horiz]
  rw [rule t,vertical,evol _ (inside hp),grad]
  change R (toZ (fromZ p),_) = R (p,_)
  rw [inv]
  rfl

end
end Conformal49.LongThreeCK
