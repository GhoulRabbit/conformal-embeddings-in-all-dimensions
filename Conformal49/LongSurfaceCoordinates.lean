import Conformal49.LongSurfaceRealization

/-! Undo the cubic normalization. The metric and all prescribed first and
second derivatives belong to a single embedding in the original chart. -/
namespace Conformal49.LongSurfaceCoordinates
noncomputable section
open Set Filter Schlafli.DirectionalJetWords LongCubic LongGram LongSurfaceCK
open LongSurfaceRealization LongSurfaceEvolution
open scoped ContDiff Topology

def pull (T : Tri ℝ) (g : Metric) : Metric where
  xx := LongShear.pulledTangent T 1 1 g.xx g.xt g.xt g.tt
  xt := LongShear.pulledMixed T 1 g.xt g.tt
  tt := g.tt ∘ LongShear.chart T

theorem pullA (T : Tri ℝ) (g : Metric) {p : D} (h : g.analytic (LongShear.chart T p)) :
    (pull T g).analytic p := by
  have P := LongShear.chartA T p
  have A := LongShear.slopeA T 1 p
  have tt := h.2.2.comp P
  have xt := h.2.1.comp P
  exact ⟨(((h.1.comp P).sub (A.mul xt)).sub (A.mul xt)).add ((A.mul A).mul tt),
    xt.sub (A.mul tt),tt⟩

theorem cubic_neg (T : Tri ℝ) (x : ℝ) : cubic (-T) x = -cubic T x := by simp [cubic,neg_div]
theorem symmetric_neg {T : Tri ℝ} (s : Symmetric T) : Symmetric (-T) :=
  ⟨fun a b c => by simp [s.first a b c],fun a b c => by simp [s.last a b c]⟩

theorem inverse (T : Tri ℝ) (z : D) : LongShear.chart T (LongShear.chart (-T) z) = z := by
  ext <;> simp [LongShear.chart,cubic_neg]

section CoordinateJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem slopeF {T : Tri X} (s : Symmetric T) (b : X) :
    fderiv ℝ (LongShear.slope T b) (0 : X × ℝ) = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  change dir a (LongShear.slope T b) 0 = 0
  rw [LongShear.slope_rate T s]
  simp

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem chain (T : Tri X) {H : X × ℝ → Y} {p : X × ℝ} (h : AnalyticAt ℝ H (LongShear.chart T p)) (a : X × ℝ) :
    dir a (H ∘ LongShear.chart T) p = dir a H (LongShear.chart T p) -
      LongShear.slope T a.1 p • dir LongShear.tm H (LongShear.chart T p) := by
  change fderiv ℝ (H ∘ LongShear.chart T) p a = _
  rw [fderiv_comp p h.differentiableAt (LongShear.chartA T p).differentiableAt,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ H _ (dir a (LongShear.chart T) p) = _
  rw [LongShear.dchart]
  have axis : (a.1,a.2-dir a.1 (cubic T) p.1) = a - LongShear.slope T a.1 p • LongShear.tm := by
    ext <;> simp [LongShear.tm,LongShear.slope]
  rw [axis,map_sub,map_smul]
  rfl

omit [CompleteSpace Y] in
theorem first0 (T : Tri X) (s : Symmetric T) {H : X × ℝ → Y} (ha : AnalyticAt ℝ H 0) (a : X × ℝ) :
    dir a (H ∘ LongShear.chart T) 0 = dir a H 0 := by
  rw [chain T (by simpa using ha) a]
  simp [LongShear.slope_zero T s]

theorem second0 (T : Tri X) (s : Symmetric T) {H : X × ℝ → Y} (ha : AnalyticAt ℝ H 0) (a b : X × ℝ) :
    dir a (dir b (H ∘ LongShear.chart T)) 0 = dir a (dir b H) 0 := by
  let Φ := LongShear.chart T
  have H₀ : AnalyticAt ℝ H (Φ 0) := by simpa [Φ] using ha
  have ΦA : AnalyticAt ℝ Φ 0 := LongShear.chartA T 0
  have hbA := (dirA H₀ b).comp ΦA
  have htA := (dirA H₀ LongShear.tm).comp ΦA
  have sl := LongShear.slopeA T b.1 (0 : X × ℝ)
  have near := ΦA.continuousAt.tendsto.eventually H₀.eventually_analyticAt
  have eq : dir b (H ∘ Φ) =ᶠ[𝓝 0] fun z =>
      dir b H (Φ z) - LongShear.slope T b.1 z • dir LongShear.tm H (Φ z) := by
    filter_upwards [near] with z hz using chain T hz b
  have flat : HasFDerivAt (fun z => LongShear.slope T b.1 z • dir LongShear.tm H (Φ z))
      (0 : (X × ℝ) →L[ℝ] Y) 0 := by
    have zr : (0 : (X × ℝ) →L[ℝ] ℝ).smulRight (dir LongShear.tm H (Φ 0)) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    simpa [LongShear.slope_zero T s,slopeF s b.1,zr] using
      sl.differentiableAt.hasFDerivAt.smul htA.differentiableAt.hasFDerivAt
  have d := hbA.differentiableAt.hasFDerivAt.sub flat
  calc
    _ = dir a (fun z => dir b H (Φ z) - LongShear.slope T b.1 z • dir LongShear.tm H (Φ z)) 0 :=
      congrArg (fun L : (X × ℝ) →L[ℝ] Y => L a) eq.fderiv_eq
    _ = dir a ((dir b H) ∘ Φ) 0 := by
      exact congrArg (fun L : (X × ℝ) →L[ℝ] Y => L a) (d.fderiv.trans (sub_zero _))
    _ = _ := first0 T s (dirA ha b) a

end CoordinateJets

private theorem vertical {h : D → ℝ} (ha : AnalyticAt ℝ h 0) :
    HasDerivAt (fun t : ℝ => h (0,t)) (dir dt h 0) 0 :=
  ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => ((0:ℝ),t)) 0
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))

theorem curvature_invariant (T : Tri ℝ) (s : Symmetric T) (g : Metric) (ha : g.analytic 0) :
    (pull T g).curvature 0 = g.curvature 0 := by
  have hv : AnalyticAt ℝ (fun t : ℝ => ((0:ℝ),t)) 0 := analyticAt_const.prod analyticAt_id
  have near : ∀ᶠ t : ℝ in 𝓝 0, g.analytic (0,t) := by
    filter_upwards [hv.continuousAt.tendsto.eventually ha.1.eventually_analyticAt,
      hv.continuousAt.tendsto.eventually ha.2.1.eventually_analyticAt,
      hv.continuousAt.tendsto.eventually ha.2.2.eventually_analyticAt] with t a b c using ⟨a,b,c⟩
  have eq : (fun t : ℝ => (pull T g).gamma (0,t)) =ᶠ[𝓝 0] fun t => g.gamma (0,t) := by
    filter_upwards [near] with t h
    have fixed : LongShear.chart T ((0:ℝ),t) = (0,t) := by simp [LongShear.chart,cubic]
    have h' : g.analytic (LongShear.chart T ((0:ℝ),t)) := fixed.symm ▸ h
    have H := LongShear.transform T s 1 1 h'.1 h'.2.1 h'.2.1 h'.2.2
    simpa [fixed,LongShear.slope,first T s] using H
  have ga := (pull T g).gammaA (pullA T g (p:=0) (by simpa using ha))
  have eqΓ := (vertical ga).deriv.symm.trans (eq.deriv_eq.trans (vertical (g.gammaA ha)).deriv)
  exact congrArg₂ (fun u v : ℝ => u-v/2) eqΓ (second0 T s ha.2.2 dx dx)

theorem mixed_time (T : Tri ℝ) (s : Symmetric T) (g : Metric) (ha : g.analytic 0) :
    dir dt (pull T g).xt 0 = dir dt g.xt 0 := by
  let Φ := LongShear.chart T
  have hx := (show AnalyticAt ℝ g.xt (Φ 0) by simpa [Φ] using ha.2.1).comp (LongShear.chartA T 0)
  have ht := (show AnalyticAt ℝ g.tt (Φ 0) by simpa [Φ] using ha.2.2).comp (LongShear.chartA T 0)
  have ds := (LongShear.slopeA T 1 (0:D)).differentiableAt.hasFDerivAt
  have flat : HasFDerivAt (fun z => LongShear.slope T 1 z * g.tt (Φ z)) (0 : D →L[ℝ] ℝ) 0 := by
    simpa [slopeF s 1,LongShear.slope_zero T s] using ds.mul ht.differentiableAt.hasFDerivAt
  have d := hx.differentiableAt.hasFDerivAt.sub flat
  calc
    _ = dir dt (g.xt ∘ Φ) 0 :=
      congrArg (fun L : D →L[ℝ] ℝ => L dt) (d.fderiv.trans (sub_zero _))
    _ = _ := first0 T s ha.2.1 dt

theorem isometry_original (T : Tri ℝ) (s : Symmetric T) (g : Metric) {n : ℕ}
    {F : D → Vec n} {z : D} (ha : AnalyticAt ℝ F (LongShear.chart (-T) z))
    (h : isometry (pull T g) F (LongShear.chart (-T) z)) :
    isometry g (F ∘ LongShear.chart (-T)) z := by
  let y := LongShear.chart (-T) z
  let k := LongShear.slope T 1 y
  have neg : LongShear.slope (-T) dx.1 z = -k := by
    simp [LongShear.slope,first (-T) (symmetric_neg s),k,y,LongShear.chart,first T s,dx,neg_div]
  have zero : LongShear.slope (-T) dt.1 z = 0 := by
    simp [LongShear.slope,first (-T) (symmetric_neg s),dt]
  have x : dir dx (F ∘ LongShear.chart (-T)) z = dir dx F y + k • dir dt F y := by
    rw [chain (-T) ha dx,neg,neg_smul,sub_neg_eq_add]
    rfl
  have t : dir dt (F ∘ LongShear.chart (-T)) z = dir dt F y := by
    rw [chain (-T) ha dt,zero,zero_smul,sub_zero]
  have yy : LongShear.chart T y = z := inverse T z
  obtain ⟨xx,xt,tt⟩ := h
  change dir dx F y ⬝ᵥ dir dx F y = g.xx (LongShear.chart T y) - k*g.xt (LongShear.chart T y)
    - k*g.xt (LongShear.chart T y) + k*k*g.tt (LongShear.chart T y) at xx
  change dir dx F y ⬝ᵥ dir dt F y = g.xt (LongShear.chart T y) - k*g.tt (LongShear.chart T y) at xt
  change dir dt F y ⬝ᵥ dir dt F y = g.tt (LongShear.chart T y) at tt
  rw [yy] at xx xt tt
  have tx := (dotProduct_comm (dir dt F y) (dir dx F y)).trans xt
  unfold isometry
  rw [x,t]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,xx,xt,tx,tt]
  constructor
  · ring
  constructor
  · ring
  · trivial

theorem undo (T : Tri ℝ) (s : Symmetric T) (g : Metric) {m : ℕ} (B K L : Vec m)
    (H : Realized (pull T g) B K L) : Realized g B K L := by
  obtain ⟨U,F,op,z,fa,_,iso,f₀,fx,ft,fxx,fxt,ftt⟩ := H
  let Φ := LongShear.chart (-T)
  have ΦA := LongShear.chartA (-T)
  have Φ₀ : Φ 0 = 0 := LongShear.origin _
  let S := Φ ⁻¹' U
  have os : IsOpen S := op.preimage (continuous_iff_continuousAt.mpr fun p => (ΦA p).continuousAt)
  have zS : (0:D) ∈ S := show Φ 0 ∈ U from Φ₀.symm ▸ z
  have ga (p) (hp : p ∈ S) : AnalyticAt ℝ (F ∘ Φ) p := (fa _ hp).comp (ΦA p)
  have first' (a) := first0 (-T) (symmetric_neg s) (fa 0 z) a
  have second' (a b) := second0 (-T) (symmetric_neg s) (fa 0 z) a b
  have DX := (first' dx).trans fx
  have DT := (first' dt).trans ft
  obtain ⟨W,sub,ow,zw,emb⟩ := Schlafli.FourConformalLocal.embedding_near os zS
    (fun p hp => (ga p hp).contDiffAt.contDiffWithinAt) (differential_injective DX DT)
  refine ⟨W,F ∘ Φ,ow,zw,fun p hp => ga p (sub hp),emb,fun p hp =>
    isometry_original T s g (fa _ (sub hp)) (iso _ (sub hp)),?_,DX,DT,
    (second' dx dx).trans fxx,(second' dx dt).trans fxt,(second' dt dt).trans ftt⟩
  simpa [Function.comp_apply,Φ₀] using f₀

/-- Long's full two-dimensional prescribed-jet theorem, in the original
coordinates, using only the standard first-order analytic PDE theorem. -/
theorem surface {m : ℕ} (ck : FirstOrder (State (Vec (m+2)))) (g : Metric) (B K L : Vec m)
    (rank : B ≠ 0) (ha : g.analytic 0) (xx : g.xx 0 = 1) (xt : g.xt 0 = 0) (tt : g.tt 0 = 1)
    (da : fderiv ℝ g.xx 0 = 0) (dc : fderiv ℝ g.xt 0 = 0) (dh : fderiv ℝ g.tt 0 = 0)
    (gauss : g.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K) : Realized g B K L := by
  let T := LongShear.surfaceCorrection g.xx g.xt B K
  have s : Symmetric T := LongShear.scalar_symmetric _
  have data := LongShear.initial_line_from_metric g.xx g.xt g.tt B K rank ha.1 ha.2.1 ha.2.2 xx xt tt da dc dh
  apply undo T s g B K L
  apply realize_line (normal_of_first ck) (pull T g) B K L rank (pullA T g (by simpa using ha))
  · rw [mixed_time T s g ha]; simp [dir,dc]
  · exact (first0 T s ha.2.2 dx).trans (by simp [dir,dh])
  · exact (first0 T s ha.2.2 dt).trans (by simp [dir,dh])
  · exact (curvature_invariant T s g ha).trans gauss
  · exact data

end
end Conformal49.LongSurfaceCoordinates
