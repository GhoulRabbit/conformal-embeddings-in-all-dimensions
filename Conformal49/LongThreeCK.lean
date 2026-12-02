import Conformal49.LongThreeMetric

/-! The Cauchy theorem used to extend a surface in its third coordinate.
The two spatial derivatives are independent unknowns until their gradient
constraints have been propagated on the entire solution cylinder. -/
namespace Conformal49.LongThreeCK
noncomputable section
open Set Filter LongThreeMetric
open Schlafli.DirectionalJetWords (dir dir_congr swap)
open LongSurfaceCK (D dirA linear_dir)
open scoped ContDiff Topology

abbrev I := Fin 2
abbrev State (W : Type*) := W × ((I → W) × W)
abbrev Args (W : Type*) := Z × (W × (I → W))
abbrev Jet (W : Type*) := (Z × ((I → W) × W)) × ((I → I → W) × (I → W))
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def jet (F : Z → W) (p : Z) : Jet W :=
  ((p,(fun i => dir (sp i) F p),dir t F p),
    (fun i j => dir (sp i) (dir (sp j) F) p),fun i => dir (sp i) (dir t F) p)

def sliceJet (f v : D → W) (x : D) : Jet W :=
  (((x,0),(fun i => dir (axis i) f x),v x),
    (fun i j => dir (axis i) (dir (axis j) f) x),fun i => dir (axis i) v x)

def FirstOrder (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (R : Args Y → Y) (f : D → Y), AnalyticAt ℝ f 0 →
    AnalyticAt ℝ R (0,f 0,fun i => dir (axis i) f 0) →
    ∃ (S : Set D) (T : Set ℝ) (u : Z → Y), IsOpen S ∧ 0 ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧
      IsPreconnected T ∧ AnalyticOnNhd ℝ u (S ×ˢ T) ∧ (∀ x ∈ S, u (x,0) = f x) ∧
      ∀ p ∈ S ×ˢ T, dir t u p = R (p,u p,fun i => dir (sp i) u p)

def NormalCK (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (R : Jet Y → Y) (f v : D → Y), AnalyticAt ℝ f 0 → AnalyticAt ℝ v 0 →
    AnalyticAt ℝ R (sliceJet f v 0) →
    ∃ (S : Set D) (T : Set ℝ) (F : Z → Y), IsOpen S ∧ 0 ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧
      IsPreconnected T ∧ AnalyticOnNhd ℝ F (S ×ˢ T) ∧
      (∀ x ∈ S, F (x,0) = f x) ∧ (∀ x ∈ S, dir t F (x,0) = v x) ∧
      ∀ p ∈ S ×ˢ T, dir t (dir t F) p = R (jet F p)

theorem trace_dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set D} (hs : IsOpen S) {F : Z → Y} {f : D → Y}
    (trace : ∀ x ∈ S, F (x,0) = f x) {x : D} (hx : x ∈ S)
    (ha : DifferentiableAt ℝ F (x,0)) (i : I) :
    dir (sp i) F (x,0) = dir (axis i) f x := by
  let inc : D →L[ℝ] Z := (ContinuousLinearMap.id ℝ D).prod 0
  have d := (ha.hasFDerivAt.comp (f:=fun y : D => (y,(0:ℝ))) x inc.hasFDerivAt).fderiv
  calc
    _ = dir (axis i) (fun y => F (y,0)) x :=
      (congrArg (fun A : D →L[ℝ] Y => A (axis i)) d).symm
    _ = _ := dir_congr hs trace _ hx

private def pos : State W →L[ℝ] W := ContinuousLinearMap.fst ℝ _ _
private def speed : State W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
private def space (i : I) : State W →L[ℝ] W :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => W) i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def readJet (q : Args (State W)) : Jet W :=
  ((q.1,q.2.1.2),(fun i j => (q.2.2 i).2.1 j),fun i => (q.2.2 i).2.2)

theorem normal_of_first (ck : FirstOrder (State W)) : NormalCK W := by
  intro R f v hf hv hR
  let u₀ (x : D) : State W := (f x,(fun i => dir (axis i) f x),v x)
  have ua₀ : AnalyticAt ℝ u₀ 0 := hf.prod ((analyticAt_pi_iff.mpr fun i => dirA hf (axis i)).prod hv)
  let b : Args (State W) := (0,u₀ 0,fun i => dir (axis i) u₀ 0)
  have read₀ : readJet b = sliceJet f v 0 := by
    refine Prod.ext rfl (Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_))
    · exact (linear_dir (space j) ua₀.differentiableAt (axis i)).symm
    · exact (linear_dir speed ua₀.differentiableAt (axis i)).symm
  have A : ContDiffAt ℝ ω (id : Args (State W) → Args (State W)) b := contDiffAt_id
  have grad (i : I) : AnalyticAt ℝ (fun q : Args (State W) => q.2.2 i) b :=
    analyticAt_pi_iff.mp A.snd.snd.analyticAt i
  have dvel : AnalyticAt ℝ (fun (q : Args (State W)) i => (q.2.2 i).2.2) b :=
    analyticAt_pi_iff.mpr fun i => (grad i).contDiffAt.snd.snd.analyticAt
  have dgrad : AnalyticAt ℝ (fun (q : Args (State W)) i j => (q.2.2 i).2.1 j) b :=
    analyticAt_pi_iff.mpr fun i => (grad i).contDiffAt.snd.fst.analyticAt
  have readA : AnalyticAt ℝ (readJet : Args (State W) → Jet W) b :=
    (A.fst.analyticAt.prod A.snd.fst.snd.analyticAt).prod (dgrad.prod dvel)
  let Q (q : Args (State W)) : State W := (q.2.1.2.2,(fun i => (q.2.2 i).2.2),R (readJet q))
  have qA : AnalyticAt ℝ Q b :=
    A.snd.fst.snd.snd.analyticAt.prod (dvel.prod ((show AnalyticAt ℝ R (readJet b) from read₀.symm ▸ hR).comp readA))
  obtain ⟨S,T,u,hs,s₀,ht,t₀,conn,ua,init,ev⟩ := ck Q u₀ ua₀ qA
  let Ω := S ×ˢ T
  have ho : IsOpen Ω := hs.prod ht
  let F := fun z => pos (u z)
  let V := fun z => speed (u z)
  let P := fun i z => space i (u z)
  have fa (z) (hz : z ∈ Ω) : AnalyticAt ℝ F z := ((pos (W:=W)).analyticAt _).comp (ua z hz)
  have pa (i) (z) (hz : z ∈ Ω) : AnalyticAt ℝ (P i) z := ((space (W:=W) i).analyticAt _).comp (ua z hz)
  have tr (x) (hx : x ∈ S) : F (x,0) = f x := congrArg pos (init x hx)
  have ft : EqOn (dir t F) V Ω := fun z hz =>
    (linear_dir pos (ua z hz).differentiableAt t).trans (congrArg pos (ev z hz))
  have pt (i) : EqOn (dir t (P i)) (dir (sp i) V) Ω := fun z hz =>
    (linear_dir (space i) (ua z hz).differentiableAt t).trans
      ((congrArg (space i) (ev z hz)).trans (linear_dir speed (ua z hz).differentiableAt (sp i)).symm)
  have px (i) : EqOn (P i) (dir (sp i) F) Ω := by
    have zero := AnalyticMetricConstraints.Cylinder.integrate_time (S:=S) ht conn t₀
      (f:=fun z => P i z - dir (sp i) F z)
      (fun z hz => (pa i z hz).differentiableAt.sub (dirA (fa z hz) (sp i)).differentiableAt)
      (fun x hx => sub_eq_zero.mpr ((congrArg (space i) (init x hx)).trans
        (trace_dir hs tr hx (fa (x,0) ⟨hx,t₀⟩).differentiableAt i).symm))
      (by
        intro z hz
        change fderiv ℝ (fun y => P i y - dir (sp i) F y) z t = 0
        rw [fderiv_sub (pa i z hz).differentiableAt (dirA (fa z hz) (sp i)).differentiableAt,
          ContinuousLinearMap.sub_apply]
        change dir t (P i) z - dir t (dir (sp i) F) z = 0
        rw [pt i hz,swap (fa z hz).contDiffAt t (sp i),dir_congr ho ft (sp i) hz,sub_self])
    exact fun z hz => sub_eq_zero.mp (zero hz)
  refine ⟨S,T,F,hs,s₀,ht,t₀,conn,fa,tr,fun x hx =>
    (ft ⟨hx,t₀⟩).trans (congrArg speed (init x hx)),?_⟩
  intro z hz
  have vis : readJet (z,u z,fun i => dir (sp i) u z) = jet F z := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => px i hz) (ft hz).symm))
      (Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => ?_))
    · exact (linear_dir (space j) (ua z hz).differentiableAt (sp i)).symm.trans (dir_congr ho (px j) (sp i) hz)
    · exact (linear_dir speed (ua z hz).differentiableAt (sp i)).symm.trans (dir_congr ho ft (sp i) hz).symm
  exact (dir_congr ho ft t hz).trans ((linear_dir speed (ua z hz).differentiableAt t).trans
    ((congrArg speed (ev z hz)).trans (congrArg R vis)))

theorem trace_jet {S : Set D} {T : Set ℝ} (hs : IsOpen S) (t₀ : 0 ∈ T)
    {F : Z → W} {f v : D → W} (fa : AnalyticOnNhd ℝ F (S ×ˢ T))
    (tr : ∀ x ∈ S, F (x,0) = f x) (vel : ∀ x ∈ S, dir t F (x,0) = v x)
    {x : D} (hx : x ∈ S) : jet F (x,0) = sliceJet f v x := by
  have a := fa (x,0) ⟨hx,t₀⟩
  have sp₀ (i) (y) (hy : y ∈ S) := trace_dir hs tr hy (fa (y,0) ⟨hy,t₀⟩).differentiableAt i
  exact Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => sp₀ i x hx) (vel x hx)))
    (Prod.ext (funext fun i => funext fun j => trace_dir hs (sp₀ j) hx (dirA a (sp j)).differentiableAt i)
      (funext fun i => trace_dir hs vel hx (dirA a t).differentiableAt i))

end
end Conformal49.LongThreeCK
