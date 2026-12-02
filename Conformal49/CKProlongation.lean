import Conformal49.CKFirstOrder

/-! The quasilinear reduction for first-order analytic Cauchy equations.
Adjoin the spatial gradient as an independent field. Its time equation
contains the first spatial derivatives of the augmented field only linearly.
The initial gradient constraint propagates exactly on the same cylinder. -/
namespace Conformal49.CKProlongation
noncomputable section
open Filter Set Schlafli.DirectionalJetWords
open scoped ContDiff Topology
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
abbrev X (d : ℕ) := Fin d → ℝ
abbrev Dom (d : ℕ) := X d × ℝ
abbrev Aug (d : ℕ) (V : Type*) := V × (Fin d → V)
abbrev Data (d : ℕ) (V : Type*) := Dom d × Aug d V

def ex (a : Fin d) : Dom d := (Pi.single a 1,0)
def et : Dom d := (0,1)

def extendRhs (R : Data d V → V) (q : Data d V) (H : Fin d → Aug d V) : Aug d V :=
  (R q, fun a => fderiv ℝ R q (ex a,H a))

omit [CompleteSpace V] in
/-- The highest derivatives have a genuine continuous-linear coefficient. -/
theorem affine (R : Data d V → V) (q : Data d V) :
    ∃ L : (Fin d → Aug d V) →L[ℝ] Aug d V,
      ∀ H, extendRhs R q H = extendRhs R q 0 + L H := by
  let J := ContinuousLinearMap.inr ℝ (Dom d) (Aug d V)
  let row (a : Fin d) := ((fderiv ℝ R q).comp J).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => Aug d V) a)
  refine ⟨(0 : (Fin d → Aug d V) →L[ℝ] V).prod (ContinuousLinearMap.pi row),?_⟩
  intro H
  apply Prod.ext
  · simp [extendRhs]
  · funext a
    change fderiv ℝ R q (ex a,H a) = fderiv ℝ R q (ex a,0) + fderiv ℝ R q (0,H a)
    rw [← map_add]; congr 1; simp

theorem analytic_extendRhs (R : Data d V → V) (q : Data d V) (H : Fin d → Aug d V)
    (h : AnalyticAt ℝ R q) :
    AnalyticAt ℝ (fun x : Data d V × (Fin d → Aug d V) => extendRhs R x.1 x.2) (q,H) := by
  have fstA : AnalyticAt ℝ (Prod.fst : Data d V × (Fin d → Aug d V) → Data d V) (q,H) :=
    contDiff_fst.contDiffAt.analyticAt
  have sndA : AnalyticAt ℝ (Prod.snd : Data d V × (Fin d → Aug d V) → Fin d → Aug d V) (q,H) :=
    contDiff_snd.contDiffAt.analyticAt
  refine (h.comp fstA).prod (analyticAt_pi_iff.mpr fun a => ?_)
  have v := (analyticAt_const (v:=ex a)).prod (analyticAt_pi_iff.mp sndA a)
  exact ((h.fderiv.comp fstA).contDiffAt.clm_apply v.contDiffAt).analyticAt

def initial (u₀ : X d → V) (x : X d) : Aug d V :=
  (u₀ x,fun a => dir (Pi.single a 1) u₀ x)

theorem initial_analytic (u₀ : X d → V) (x : X d) (h : AnalyticAt ℝ u₀ x) :
    AnalyticAt ℝ (initial u₀) x :=
  h.prod (analyticAt_pi_iff.mpr fun _ => (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt)

private theorem linear_dir {E W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : W →L[ℝ] Z) {f : E → W} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    dir v (fun y => L (f y)) x = L (dir v f x) := by
  change fderiv ℝ ((fun y => L y) ∘ f) x v = _
  rw [fderiv_comp x L.differentiableAt hf,L.fderiv]; rfl

omit [CompleteSpace V] in
private theorem trace_dir {S : Set (X d)} (hs : IsOpen S) {u : Dom d → V} {u₀ : X d → V}
    (trace : EqOn (fun x => u (x,0)) u₀ S) {x : X d} (hx : x ∈ S)
    (hu : DifferentiableAt ℝ u (x,0)) (a : Fin d) :
    dir (ex a) u (x,0) = dir (Pi.single a 1) u₀ x := by
  have h := hu.hasFDerivAt.comp (f:=fun y : X d => (y,(0:ℝ))) x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x))
  calc
    _ = dir (Pi.single a 1) (fun y => u (y,0)) x := by
      change _ = fderiv ℝ (u ∘ fun y : X d => (y,(0:ℝ))) x (Pi.single a 1)
      rw [h.fderiv]; rfl
    _ = _ := dir_congr hs trace _ hx

/-- Any analytic solution of the augmented equations with consistent
initial data yields the original fully nonlinear first-order equation.
The spatial-gradient compatibility is concluded throughout the cylinder. -/
theorem recover {S : Set (X d)} {T : Set ℝ} (hs : IsOpen S) (ht : IsOpen T)
    (conn : IsPreconnected T) (tz : (0:ℝ) ∈ T) (R : Data d V → V) (u₀ : X d → V)
    (z : Dom d → Aug d V) (hz : AnalyticOnNhd ℝ z (S ×ˢ T))
    (hR : ∀ p ∈ S ×ˢ T, AnalyticAt ℝ R (p,z p))
    (trace : ∀ x ∈ S, z (x,0) = initial u₀ x)
    (evol : ∀ p ∈ S ×ˢ T, dir et z p =
      extendRhs R (p,z p) (fun a => dir (ex a) z p)) :
    let u := fun p => (z p).1
    (∀ x ∈ S, u (x,0) = u₀ x) ∧
    (∀ p ∈ S ×ˢ T, ∀ a, (z p).2 a = dir (ex a) u p) ∧
    ∀ p ∈ S ×ˢ T, dir et u p = R (p,(u p,fun a => dir (ex a) u p)) := by
  let u := fun p => (z p).1
  let P := fun a p => (z p).2 a
  let graph := fun p => (p,z p)
  let rhs := fun p => R (graph p)
  let Ω := S ×ˢ T
  have op : IsOpen Ω := hs.prod ht
  let proj₁ := ContinuousLinearMap.fst ℝ V (Fin d → V)
  let proj₂ (a : Fin d) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin d => V) a).comp
    (ContinuousLinearMap.snd ℝ V (Fin d → V))
  have uA (p) (hp : p ∈ Ω) : AnalyticAt ℝ u p := (proj₁.analyticAt _).comp (hz p hp)
  have pA (a) (p) (hp : p ∈ Ω) : AnalyticAt ℝ (P a) p := ((proj₂ a).analyticAt _).comp (hz p hp)
  have ut : EqOn (dir et u) rhs Ω := by
    intro p hp
    exact (linear_dir proj₁ (hz p hp).differentiableAt et).trans (congrArg Prod.fst (evol p hp))
  have u0 (x) (hx : x ∈ S) : u (x,0) = u₀ x := congrArg Prod.fst (trace x hx)
  have prate (a) (p) (hp : p ∈ Ω) : dir et (P a) p = dir (ex a) rhs p := by
    have ID := (hasFDerivAt_id (𝕜:=ℝ) p).prodMk (hz p hp).differentiableAt.hasFDerivAt
    have chain := (hR p hp).differentiableAt.hasFDerivAt.comp (f:=graph) p ID
    calc
      _ = (dir et z p).2 a := linear_dir (proj₂ a) (hz p hp).differentiableAt et
      _ = fderiv ℝ R (p,z p) (ex a,dir (ex a) z p) :=
        congrArg (fun q : Aug d V => q.2 a) (evol p hp)
      _ = dir (ex a) rhs p := by
        change _ = fderiv ℝ (R ∘ graph) p (ex a)
        rw [chain.fderiv]; rfl
  have spatial (p : Dom d) (hp : p ∈ Ω) (a : Fin d) : P a p = dir (ex a) u p := by
    let error := fun p => P a p - dir (ex a) u p
    have da (p) (hp : p ∈ Ω) : DifferentiableAt ℝ (dir (ex a) u) p :=
      (((uA p hp).fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt).differentiableAt
    have diff (p) (hp : p ∈ Ω) : DifferentiableAt ℝ error p :=
      (pA a p hp).differentiableAt.sub (da p hp)
    have rate (p) (hp : p ∈ Ω) : dir et error p = 0 := by
      change fderiv ℝ (fun q => P a q - dir (ex a) u q) p et = 0
      rw [fderiv_sub (pA a p hp).differentiableAt (da p hp),ContinuousLinearMap.sub_apply]
      change dir et (P a) p - dir et (dir (ex a) u) p = 0
      rw [swap ((uA p hp).contDiffAt) et (ex a),dir_congr op ut (ex a) hp,prate a p hp,sub_self]
    have line (t) (h : t ∈ T) : HasDerivAt (fun r => error (p.1,r)) 0 t := by
      have d' : HasDerivAt (fun r => error (p.1,r)) (dir et error (p.1,t)) t :=
        (diff (p.1,t) ⟨hp.1,h⟩).hasFDerivAt.comp_hasDerivAt (f:=fun r : ℝ => (p.1,r)) t
          ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t))
      rwa [rate (p.1,t) ⟨hp.1,h⟩] at d'
    have eqn := ht.is_const_of_deriv_eq_zero conn (f:=fun r => error (p.1,r))
      (fun t h => (line t h).differentiableAt.differentiableWithinAt)
      (fun t h => (line t h).deriv) hp.2 tz
    have start : P a (p.1,0) = dir (ex a) u (p.1,0) :=
      (congrArg (fun q : Aug d V => q.2 a) (trace p.1 hp.1)).trans
        (trace_dir (u:=u) (u₀:=u₀) hs (fun x hx => u0 x hx) hp.1
          (uA (p.1,0) ⟨hp.1,tz⟩).differentiableAt a).symm
    exact sub_eq_zero.mp (eqn.trans (sub_eq_zero.mpr start))
  refine ⟨u0,spatial,?_⟩
  intro p hp
  have eqn : z p = (u p,fun a => dir (ex a) u p) := Prod.ext rfl (funext (spatial p hp))
  exact (ut hp).trans (congrArg (fun y => R (p,y)) eqn)

/-- A first-order analytic existence principle restricted to right-hand
sides affine in all first derivatives. The coefficient is allowed to vary
with the point and the undifferentiated dependent variable. -/
def QuasilinearCK (d : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop :=
  ∀ (N : ((Dom d × W) × (Fin d → W)) → W) (v₀ : X d → W) (x : X d),
    (∀ q, ∃ L : (Fin d → W) →L[ℝ] W, ∀ H, N (q,H) = N (q,0) + L H) →
    AnalyticAt ℝ v₀ x →
    AnalyticAt ℝ N (((x,0),v₀ x),fun a => dir (Pi.single a 1) v₀ x) →
    ∃ (S : Set (X d)) (T : Set ℝ) (v : Dom d → W), IsOpen S ∧ x ∈ S ∧
      IsOpen T ∧ 0 ∈ T ∧ IsPreconnected T ∧ AnalyticOnNhd ℝ v (S ×ˢ T) ∧
      (∀ y ∈ S, v (y,0) = v₀ y) ∧
      ∀ p ∈ S ×ˢ T, dir et v p = N ((p,v p),fun a => dir (ex a) v p)

/-- The zero-data version to which the majorant-series proof applies. -/
def ZeroDataCK (d : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop :=
  ∀ (N : ((Dom d × W) × (Fin d → W)) → W) (x : X d),
    (∀ q, ∃ L : (Fin d → W) →L[ℝ] W, ∀ H, N (q,H) = N (q,0) + L H) →
    AnalyticAt ℝ N (((x,0),0),0) →
    ∃ (S : Set (X d)) (T : Set ℝ) (v : Dom d → W), IsOpen S ∧ x ∈ S ∧
      IsOpen T ∧ 0 ∈ T ∧ IsPreconnected T ∧ AnalyticOnNhd ℝ v (S ×ˢ T) ∧
      (∀ y ∈ S, v (y,0) = 0) ∧
      ∀ p ∈ S ×ˢ T, dir et v p = N ((p,v p),fun a => dir (ex a) v p)

/-- Subtract the given analytic initial function. Its true spatial
derivatives translate the gradient arguments of the right-hand side. -/
theorem quasilinear_of_zero_data (ck : ZeroDataCK d V) : QuasilinearCK d V := by
  intro N v₀ x linear initialA Na
  let grad := fun (y : X d) (a : Fin d) => dir (Pi.single a 1) v₀ y
  let args := fun q : ((Dom d × V) × (Fin d → V)) =>
    ((q.1.1,q.1.2 + v₀ q.1.1.1),q.2 + grad q.1.1.1)
  let N' := N ∘ args
  have affine' (q : Dom d × V) : ∃ L : (Fin d → V) →L[ℝ] V,
      ∀ H, N' (q,H) = N' (q,0) + L H := by
    let q' := (q.1,q.2+v₀ q.1.1)
    obtain ⟨L,h⟩ := linear q'
    refine ⟨L,?_⟩
    intro H
    change N (q',H + grad q.1.1) = N (q',0 + grad q.1.1) + L H
    rw [zero_add,h (H + grad q.1.1),h (grad q.1.1),map_add]
    abel
  let base : (Dom d × V) × (Fin d → V) := (((x,0),0),0)
  have fstA : AnalyticAt ℝ (fun q : (Dom d × V) × (Fin d → V) => q.1) base :=
    contDiff_fst.contDiffAt.analyticAt
  have sndA : AnalyticAt ℝ (fun q : (Dom d × V) × (Fin d → V) => q.2) base :=
    contDiff_snd.contDiffAt.analyticAt
  let Input := (Dom d × V) × (Fin d → V)
  have domA : AnalyticAt ℝ (fun q : Input => q.1.1) base := (contDiff_fst.contDiffAt.analyticAt).comp fstA
  have spaceA : AnalyticAt ℝ (fun q : Input => q.1.1.1) base := (contDiff_fst.contDiffAt.analyticAt).comp domA
  have valA : AnalyticAt ℝ (fun q : Input => q.1.2) base := (contDiff_snd.contDiffAt.analyticAt).comp fstA
  have gA : AnalyticAt ℝ grad x :=
    analyticAt_pi_iff.mpr fun _ => (initialA.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
  have shiftV : AnalyticAt ℝ (fun q : Input => v₀ q.1.1.1) base :=
    initialA.comp (x:=base) (f:=fun q : Input => q.1.1.1) spaceA
  have shiftH : AnalyticAt ℝ (fun q : Input => grad q.1.1.1) base :=
    gA.comp (x:=base) (f:=fun q : Input => q.1.1.1) spaceA
  have argA : AnalyticAt ℝ args base := (domA.prod (valA.add shiftV)).prod (sndA.add shiftH)
  have hb : args base = (((x,0),v₀ x),grad x) := by simp [args,base]
  have hNa : AnalyticAt ℝ N (args base) := by rw [hb]; exact Na
  obtain ⟨S,T,v,os,sx,ot,tz,conn,va,init,evol⟩ := ck N' x affine' (hNa.comp argA)
  obtain ⟨U,sub,ou,ux⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 x, y ∈ S from os.mem_nhds sx).and initialA.eventually_analyticAt)
  let u := fun p : Dom d => v p + v₀ p.1
  have pulled (p : Dom d) (h : p ∈ U ×ˢ T) : AnalyticAt ℝ (fun q : Dom d => v₀ q.1) p :=
    (sub h.1).2.comp (f:=Prod.fst) contDiff_fst.contDiffAt.analyticAt
  have domain {p : Dom d} (h : p ∈ U ×ˢ T) : p ∈ S ×ˢ T := ⟨(sub h.1).1,h.2⟩
  have changeD (p : Dom d) (h : p ∈ U ×ˢ T) (w : Dom d) :
      dir w u p = dir w v p + dir w.1 v₀ p.1 := by
    unfold u dir
    rw [fderiv_add (va p (domain h)).differentiableAt (pulled p h).differentiableAt,
      ContinuousLinearMap.add_apply]
    congr 1
    change fderiv ℝ (v₀ ∘ Prod.fst) p w = _
    rw [fderiv_comp p (sub h.1).2.differentiableAt differentiableAt_fst,fderiv_fst]
    rfl
  refine ⟨U,T,u,ou,ux,ot,tz,conn,fun p hp => (va p (domain hp)).add (pulled p hp),
    fun y hy => by simp [u,init y (sub hy).1],?_⟩
  intro p hp
  have ht' : dir et u p = dir et v p := by rw [changeD p hp]; simp [et,dir]
  have hs' : (fun a => dir (ex a) u p) = (fun a => dir (ex a) v p) + grad p.1 :=
    funext fun a => changeD p hp (ex a)
  rw [ht',evol p (domain hp),hs']
  rfl

open CKFirstOrder (State Components partState)

private theorem parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {w : E → State} {x : E} (dw : DifferentiableAt ℝ w x) :
    partState v w x = dir v w x := by
  let B := (Fin 3 → Components) × Components
  let fst' := ContinuousLinearMap.fst ℝ Components B
  let snd' := ContinuousLinearMap.snd ℝ Components B
  let pos := (ContinuousLinearMap.fst ℝ (Fin 3 → Components) Components).comp snd'
  let vel := (ContinuousLinearMap.snd ℝ (Fin 3 → Components) Components).comp snd'
  let entry (k : Fin 10) := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 10 => ℝ) k
  let axis' (a : Fin 3) := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => Components) a
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun a => funext fun k => ?_) (funext fun k => ?_))
  · exact linear_dir ((entry k).comp fst') dw v
  · exact linear_dir ((entry k).comp ((axis' a).comp pos)) dw v
  · exact linear_dir ((entry k).comp vel) dw v

/-- Cauchy–Kovalevskaya in ordinary fully nonlinear first-order form,
with the domain and all unknown derivatives recorded explicitly. -/
def NonlinearCK (d : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop :=
  ∀ (R : Data d W → W) (u₀ : X d → W) (x : X d), AnalyticAt ℝ u₀ x →
    AnalyticAt ℝ R ((x,0),initial u₀ x) →
    ∃ (S : Set (X d)) (T : Set ℝ) (u : Dom d → W), IsOpen S ∧ x ∈ S ∧ IsOpen T ∧
      0 ∈ T ∧ IsPreconnected T ∧ AnalyticOnNhd ℝ u (S ×ˢ T) ∧ (∀ y ∈ S, u (y,0) = u₀ y) ∧
      ∀ p ∈ S ×ˢ T, dir et u p = R (p,u p,fun a => dir (ex a) u p)

/-- Prolong, restrict to a common analytic cylinder and recover the original
equations. The same proof works for each slice in the dimensional induction. -/
theorem nonlinear_of_quasilinear (ck : QuasilinearCK d (Aug d V)) : NonlinearCK d V := by
  intro R u₀ x hu hr
  let v₀ := initial u₀
  let N := fun p : (Data d V × (Fin d → Aug d V)) => extendRhs R p.1 p.2
  obtain ⟨S,T,z,hs,hx,ht,hzero,_,hz,trace,equation⟩ :=
    ck N v₀ x (affine R) (initial_analytic u₀ x hu) (analytic_extendRhs R _ _ hr)
  let p₀ : Dom d := (x,0)
  have center : p₀ ∈ S ×ˢ T := ⟨hx,hzero⟩
  have base : AnalyticAt ℝ R (p₀,z p₀) := by
    change AnalyticAt ℝ R ((x,0),z (x,0))
    rw [trace x hx]
    exact hr
  have valid : ∀ᶠ p in 𝓝 p₀, AnalyticAt ℝ R (p,z p) :=
    (analyticAt_id.prod (hz p₀ center)).continuousAt.tendsto.eventually base.eventually_analyticAt
  have nearby : ∀ᶠ p in 𝓝 p₀, p ∈ S ×ˢ T ∧ AnalyticAt ℝ R (p,z p) := by
    filter_upwards [(hs.prod ht).mem_nhds center,valid] with p h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp nearby
  let U := Metric.ball x ε
  let I := Metric.ball (0:ℝ) ε
  have incl {p : Dom d} (h : p ∈ U ×ˢ I) : p ∈ S ×ˢ T ∧ AnalyticAt ℝ R (p,z p) :=
    ball (show dist p p₀ < ε from max_lt h.1 h.2)
  have cz : (0:ℝ) ∈ I := Metric.mem_ball_self hε
  have localTrace (y) (hy : y ∈ U) : z (y,0) = initial u₀ y :=
    trace y (incl (p:=(y,0)) ⟨hy,cz⟩).1.1
  have localZ : AnalyticOnNhd ℝ z (U ×ˢ I) := fun p hp => hz p (incl hp).1
  have hc := (convex_ball (0:ℝ) ε).isPreconnected
  obtain ⟨h0,_,pde⟩ := recover Metric.isOpen_ball Metric.isOpen_ball hc cz R u₀ z localZ
    (fun _ hp => (incl hp).2) localTrace (fun p hp => equation p (incl hp).1)
  let u := fun p => (z p).1
  have ua : AnalyticOnNhd ℝ u (U ×ˢ I) := fun p hp =>
    ((ContinuousLinearMap.fst ℝ V (Fin d → V)).analyticAt _).comp (localZ p hp)
  exact ⟨U,I,u,Metric.isOpen_ball,Metric.mem_ball_self hε,Metric.isOpen_ball,cz,hc,ua,h0,pde⟩

theorem nonlinear_of_zero_data (ck : ZeroDataCK d (Aug d V)) : NonlinearCK d V :=
  nonlinear_of_quasilinear (quasilinear_of_zero_data ck)

/-- The actual nonlinear CK premise used by the four-dimensional geometry
follows from the quasilinear existence theorem. Shrinking to a common
cylinder keeps R analytic at every solution jet used in the proof. -/
theorem firstOrderCK_of_quasilinear (ck : QuasilinearCK 3 (Aug 3 State)) :
    CKFirstOrder.FirstOrderCK := by
  intro R u₀ x hu hR
  let v₀ := initial u₀
  have initEq : ((x,(0:ℝ)),v₀ x) = CKFirstOrder.initialPoint u₀ x := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
    exact (parts (Pi.single a 1) hu.differentiableAt).symm
  have hr : AnalyticAt ℝ R ((x,0),v₀ x) := initEq ▸ hR
  obtain ⟨U,I,u,ou,ux,oi,iz,hc,ua,h0,pde⟩ := nonlinear_of_quasilinear ck R u₀ x hu hr
  refine ⟨U,I,u,ou,ux,oi,iz,hc,ua,h0,?_⟩
  intro p hp
  have diff := (ua p hp).differentiableAt
  have spatial : (fun a => partState (ex a) u p) = fun a => dir (ex a) u p := funext fun a => parts _ diff
  change partState et u p = R (p,(u p,fun a => partState (ex a) u p))
  rw [parts et diff,spatial]
  exact pde p hp

theorem firstOrderCK_of_zero_data (ck : ZeroDataCK 3 (Aug 3 State)) : CKFirstOrder.FirstOrderCK :=
  firstOrderCK_of_quasilinear (quasilinear_of_zero_data ck)

end
end Conformal49.CKProlongation
