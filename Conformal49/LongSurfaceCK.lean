import Conformal49.AnalyticMetricConstraints
import Conformal49.CKProlongation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Application of the classical first-order analytic Cauchy theorem on a
line to a second-order system solved for the pure time derivative. -/
namespace Conformal49.LongSurfaceCK
noncomputable section
open Set Filter Schlafli.DirectionalJetWords
open scoped ContDiff Topology

abbrev D := ℝ × ℝ
def dx : D := (1,0)
def dt : D := (0,1)
abbrev State (W : Type*) := W × (W × W)
abbrev Jet (W : Type*) := (D × (W × W)) × (W × W)
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def jet (F : D → W) (z : D) : Jet W :=
  ((z,dir dx F z,dir dt F z),dir dx (dir dx F) z,dir dx (dir dt F) z)

def initialJet (f v : ℝ → W) : Jet W :=
  ((0,deriv f 0,v 0),deriv (deriv f) 0,deriv v 0)

/-- First-order Cauchy–Kovalevskaya for one real spatial coordinate. -/
def FirstOrder (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (R : (D × Y) × Y → Y) (f : ℝ → Y), AnalyticAt ℝ f 0 →
    AnalyticAt ℝ R ((0,f 0),deriv f 0) →
    ∃ (S T : Set ℝ) (u : D → Y), IsOpen S ∧ 0 ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧
      IsPreconnected T ∧ AnalyticOnNhd ℝ u (S ×ˢ T) ∧ (∀ x ∈ S, u (x,0) = f x) ∧
      ∀ z ∈ S ×ˢ T, dir dt u z = R ((z,u z),dir dx u z)

/-- The ordinary second-order normal form. Its right hand side can depend
on mixed and spatial second derivatives, but never on the pure time one. -/
def NormalCK (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (R : Jet Y → Y) (f v : ℝ → Y), AnalyticAt ℝ f 0 → AnalyticAt ℝ v 0 →
    AnalyticAt ℝ R (initialJet f v) →
    ∃ (S T : Set ℝ) (F : D → Y), IsOpen S ∧ 0 ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧
      IsPreconnected T ∧ AnalyticOnNhd ℝ F (S ×ˢ T) ∧
      (∀ x ∈ S, F (x,0) = f x) ∧ (∀ x ∈ S, dir dt F (x,0) = v x) ∧
      ∀ z ∈ S ×ˢ T, dir dt (dir dt F) z = R (jet F z)

theorem trace_dx {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set ℝ} {G : D → Y} {f : ℝ → Y} (ho : IsOpen S)
    (tr : ∀ x ∈ S, G (x,0) = f x) {x : ℝ} (hx : x ∈ S)
    (hG : DifferentiableAt ℝ G (x,0)) : dir dx G (x,0) = deriv f x := by
  have h : HasDerivAt (fun y : ℝ => G (y,0)) (dir dx G (x,0)) x :=
    hG.hasFDerivAt.comp_hasDerivAt (f:=fun y : ℝ => (y,(0:ℝ))) x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0:ℝ)))
  have eq : (fun t => G (t,0)) =ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy using tr y hy
  exact (h.congr_of_eventuallyEq eq.symm).deriv.symm

theorem dirA {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : E → Y} {p : E} (h : AnalyticAt ℝ f p) (a : E) : AnalyticAt ℝ (dir a f) p :=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt

theorem linear_dir {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) {f : E → Y} {p : E} (hf : DifferentiableAt ℝ f p) (a : E) :
    dir a (fun z => L (f z)) p = L (dir a f p) := by
  change fderiv ℝ (L ∘ f) p a = _
  rw [fderiv_comp p L.differentiableAt hf,L.fderiv]
  rfl

private def pos : State W →L[ℝ] W := ContinuousLinearMap.fst ℝ _ _
private def space : State W →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
private def speed : State W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

abbrev Args (W : Type*) := (D × State W) × State W
private def readJet (q : Args W) : Jet W := ((q.1.1,q.1.2.2),q.2.2)

theorem normal_of_first (ck : FirstOrder (State W)) : NormalCK W := by
  intro R f v hf hv hR
  let u₀ := fun x => (f x,(deriv f x,v x))
  have h₀ : AnalyticAt ℝ u₀ 0 := hf.prod (hf.deriv.prod hv)
  have deriv₀ : deriv u₀ 0 = (deriv f 0,(deriv (deriv f) 0,deriv v 0)) :=
    (hf.differentiableAt.hasDerivAt.prodMk
      (hf.deriv.differentiableAt.hasDerivAt.prodMk hv.differentiableAt.hasDerivAt)).deriv
  let b : Args W := ((0,u₀ 0),deriv u₀ 0)
  have coord : readJet b = initialJet f v := by simp [readJet,b,u₀,initialJet,deriv₀]
  have jA : ContDiffAt ℝ ω (id : Args W → Args W) b := contDiffAt_id
  have readA : AnalyticAt ℝ (readJet : Args W → Jet W) b :=
    (jA.fst.fst.analyticAt.prod jA.fst.snd.snd.analyticAt).prod jA.snd.snd.analyticAt
  let Q := fun q : Args W => (q.1.2.2.2,(q.2.2.2,R (readJet q)))
  have qa : AnalyticAt ℝ Q b := by
    have A : AnalyticAt ℝ R (readJet b) := coord.symm ▸ hR
    exact jA.fst.snd.snd.snd.analyticAt.prod (jA.snd.snd.snd.analyticAt.prod (A.comp readA))
  obtain ⟨S,T,u,hs,hx,ht,ht₀,conn,ua,init,evol⟩ := ck Q u₀ h₀ qa
  let F := fun z => pos (u z)
  let P := fun z => space (u z)
  let V := fun z => speed (u z)
  let Ω := S ×ˢ T
  have ho : IsOpen Ω := hs.prod ht
  have fa (z) (hz : z ∈ Ω) : AnalyticAt ℝ F z := ((pos (W:=W)).analyticAt _).comp (ua z hz)
  have pa (z) (hz : z ∈ Ω) : AnalyticAt ℝ P z := ((space (W:=W)).analyticAt _).comp (ua z hz)
  have tr (x) (hx : x ∈ S) : F (x,0) = f x := congrArg pos (init x hx)
  have ft : EqOn (dir dt F) V Ω := by
    intro z hz
    exact (linear_dir pos (ua z hz).differentiableAt dt).trans (congrArg pos (evol z hz))
  have pt : EqOn (dir dt P) (dir dx V) Ω := by
    intro z hz
    exact (linear_dir space (ua z hz).differentiableAt dt).trans
      ((congrArg space (evol z hz)).trans (linear_dir speed (ua z hz).differentiableAt dx).symm)
  have px : EqOn P (dir dx F) Ω := by
    have zero := AnalyticMetricConstraints.Cylinder.integrate_time (S:=S) ht conn ht₀
      (f:=fun z => P z - dir dx F z)
      (fun z hz => (pa z hz).differentiableAt.sub ((dirA (fa z hz) dx).differentiableAt))
      (fun x hx => sub_eq_zero.mpr ((congrArg space (init x hx)).trans
        (trace_dx hs tr hx (fa (x,0) ⟨hx,ht₀⟩).differentiableAt).symm))
      (by
        intro z hz
        change fderiv ℝ (fun y => P y - dir dx F y) z dt = 0
        rw [fderiv_sub (pa z hz).differentiableAt (dirA (fa z hz) dx).differentiableAt,
          ContinuousLinearMap.sub_apply]
        change dir dt P z - dir dt (dir dx F) z = 0
        rw [pt hz,swap (fa z hz).contDiffAt dt dx,dir_congr ho ft dx hz,sub_self])
    exact fun z hz => sub_eq_zero.mp (zero hz)
  refine ⟨S,T,F,hs,hx,ht,ht₀,conn,fa,tr,fun x hx =>
    (ft ⟨hx,ht₀⟩).trans (congrArg speed (init x hx)),?_⟩
  intro z hz
  have visible : readJet ((z,u z),dir dx u z) = jet F z := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (px hz) (ft hz).symm)) (Prod.ext ?_ ?_)
    · exact (linear_dir space (ua z hz).differentiableAt dx).symm.trans (dir_congr ho px dx hz)
    · exact (linear_dir speed (ua z hz).differentiableAt dx).symm.trans (dir_congr ho ft dx hz).symm
  calc
    dir dt (dir dt F) z = dir dt V z := dir_congr ho ft dt hz
    _ = speed (dir dt u z) := linear_dir speed (ua z hz).differentiableAt dt
    _ = R (readJet ((z,u z),dir dx u z)) := congrArg speed (evol z hz)
    _ = R (jet F z) := congrArg R visible

/-- Identify the real line with the one-coordinate spatial domain of the
common zero-data quasilinear CK theorem. This is precisely the analytic
dependency shared with the higher-dimensional construction. -/
theorem first_of_zero_data (ck : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 W)) :
    FirstOrder W := by
  intro R f fa Ra
  let read : CKProlongation.X 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 1 => ℝ) 0
  let write : ℝ →L[ℝ] CKProlongation.X 1 := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  let toPlane := read.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let fromPlane := write.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let convertJet (q : CKProlongation.Data 1 W) := ((toPlane q.1,q.2.1),q.2.2 0)
  let init := f ∘ read
  have initA : AnalyticAt ℝ init 0 := (show AnalyticAt ℝ f (read 0) by simpa using fa).comp (read.analyticAt _)
  have derivative : dir (Pi.single (0 : Fin 1) 1) init 0 = deriv f 0 := by
    change fderiv ℝ (f ∘ read) 0 (Pi.single (0 : Fin 1) 1) = deriv f 0
    rw [fderiv_comp _ (show DifferentiableAt ℝ f (read 0) by simpa using fa.differentiableAt)
      read.differentiableAt,read.fderiv,ContinuousLinearMap.comp_apply]
    have unit : read (Pi.single (0 : Fin 1) 1) = 1 := by
      change (Pi.single (0 : Fin 1) (1:ℝ) : Fin 1 → ℝ) 0 = 1
      simp
    rw [unit,read.map_zero]
    exact fderiv_deriv
  let base : CKProlongation.Data 1 W := ((0,0),CKProlongation.initial init 0)
  have b : convertJet base = ((0,f 0),deriv f 0) := by
    change ((toPlane 0,f (read 0)),dir (Pi.single (0 : Fin 1) 1) init 0) = _
    rw [map_zero,map_zero,derivative]
  have A : ContDiffAt ℝ ω (id : CKProlongation.Data 1 W → CKProlongation.Data 1 W) base := contDiffAt_id
  have ja : AnalyticAt ℝ convertJet base :=
    (((toPlane.analyticAt _).comp A.fst.analyticAt).prod A.snd.fst.analyticAt).prod
      (analyticAt_pi_iff.mp A.snd.snd.analyticAt 0)
  have rightA : AnalyticAt ℝ (R ∘ convertJet) base := (show AnalyticAt ℝ R (convertJet base) from b.symm ▸ Ra).comp ja
  obtain ⟨S,T,u,hs,x,ht,t,hc,ua,tr,ev⟩ := CKProlongation.nonlinear_of_zero_data ck
    (R ∘ convertJet) init 0 initA rightA
  let S' := write ⁻¹' S
  have sx : 0 ∈ S' := show write 0 ∈ S from write.map_zero.symm ▸ x
  have same (z : D) : toPlane (fromPlane z) = z := rfl
  have time' : fromPlane dt = CKProlongation.et := by ext i <;> rfl
  have space' : fromPlane dx = CKProlongation.ex (0 : Fin 1) := by
    apply Prod.ext
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [fromPlane,dx,CKProlongation.ex,write]
    · rfl
  have incl (z : D) (h : z ∈ S' ×ˢ T) : fromPlane z ∈ S ×ˢ T := ⟨h.1,h.2⟩
  have derivative' (z : D) (hz : z ∈ S' ×ˢ T) (a : D) :
      dir a (u ∘ fromPlane) z = dir (fromPlane a) u (fromPlane z) := by
    unfold dir
    rw [fderiv_comp _ (ua _ (incl z hz)).differentiableAt fromPlane.differentiableAt,fromPlane.fderiv]
    rfl
  refine ⟨S',T,u ∘ fromPlane,hs.preimage write.continuous,sx,ht,t,hc,
    fun z hz => (ua _ (incl z hz)).comp (fromPlane.analyticAt _),fun y hy => tr (write y) hy,?_⟩
  intro z hz
  rw [derivative' z hz dt,derivative' z hz dx,time',space',ev _ (incl z hz)]
  change R ((toPlane (fromPlane z),u (fromPlane z)),_) = _
  rw [same]
  rfl


end
end Conformal49.LongSurfaceCK
