import Conformal49.LongThreeMetric

/-! The tangential two-jet and its curvature at the centre survive the
cubic change of the transverse coordinate. In the pullback, each term
containing a slope has zero two-jet against a vanishing mixed entry. -/
namespace Conformal49.LongThreePullback
noncomputable section
open Filter Set Schlafli.DirectionalJetWords LongCubic LongSurfaceCK LongSurfaceEvolution
open LongThreeMetric
open scoped ContDiff Topology

section Differential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ}

theorem dadd (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (a : E) :
    dir a (f+g) 0 = dir a f 0 + dir a g 0 := by simp [dir,fderiv_add' hf.differentiableAt hg.differentiableAt]
theorem dsub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (a : E) :
    dir a (f-g) 0 = dir a f 0 - dir a g 0 := by simp [dir,fderiv_sub' hf.differentiableAt hg.differentiableAt]
theorem dmul {p : E} (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) (a : E) :
    dir a (f*g) p = dir a f p * g p + f p * dir a g p := by
  change fderiv ℝ (fun z => f z * g z) p a = _
  simp [dir,fderiv_mul hf.differentiableAt hg.differentiableAt,add_comm,mul_comm]

private theorem ddsub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (a b : E) :
    dir a (dir b (f-g)) 0 = dir a (dir b f) 0 - dir a (dir b g) 0 := by
  have eq : dir b (f-g) =ᶠ[𝓝 0] dir b f - dir b g := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z u v
    simp [dir,fderiv_sub' u.differentiableAt v.differentiableAt]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L a) eq.fderiv_eq).trans (dsub (dirA hf b) (dirA hg b) a)

theorem ddadd (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (a b : E) :
    dir a (dir b (f+g)) 0 = dir a (dir b f) 0 + dir a (dir b g) 0 := by
  have eq : dir b (f+g) =ᶠ[𝓝 0] dir b f + dir b g := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z u v
    simp [dir,fderiv_add' u.differentiableAt v.differentiableAt]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L a) eq.fderiv_eq).trans (dadd (dirA hf b) (dirA hg b) a)

theorem product_flat (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (fz : f 0 = 0) (df : fderiv ℝ f 0 = 0) (gz : g 0 = 0) (a b : E) :
    dir a (dir b (f*g)) 0 = 0 := by
  have eq : dir b (f*g) =ᶠ[𝓝 0] (dir b f)*g + f*(dir b g) := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z u v using dmul u v b
  change fderiv ℝ (dir b (f*g)) 0 a = _
  rw [eq.fderiv_eq]
  change dir a ((dir b f)*g + f*(dir b g)) 0 = 0
  rw [dadd ((dirA hf b).mul hg) (hf.mul (dirA hg b)) a,dmul (dirA hf b) hg,
    dmul hf (dirA hg b),gz,fz]
  simp [dir,df]

end Differential

def pulled (T : Tri D) (g : Ambient) : Ambient where
  tangent i j := LongShear.pulledTangent T (axis i) (axis j) (g.tangent i j) (g.mixed i) (g.mixed j) g.transverse
  mixed i := LongShear.pulledMixed T (axis i) (g.mixed i) g.transverse
  transverse := g.transverse ∘ LongShear.chart T

private theorem pullA (T : Tri D) {f : Z → ℝ} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (f ∘ LongShear.chart T) 0 :=
  (show AnalyticAt ℝ f (LongShear.chart T 0) by simpa using h).comp (LongShear.chartA T _)

private theorem dchart (T : Tri D) (s : Symmetric T) {f : Z → ℝ} (hf : AnalyticAt ℝ f 0) :
    fderiv ℝ (f ∘ LongShear.chart T) 0 = fderiv ℝ f 0 := by
  apply ContinuousLinearMap.ext
  intro a
  exact LongSurfaceCoordinates.first0 T s hf a

private theorem multiplied_slope (T : Tri D) (s : Symmetric T) (i : Fin 2) {f : Z → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    HasFDerivAt (LongShear.slope T (axis i) * f) (0 : Z →L[ℝ] ℝ) 0 := by
  simpa [LongSurfaceCoordinates.slopeF s,LongShear.slope_zero T s] using
    (LongShear.slopeA T (axis i) 0).differentiableAt.hasFDerivAt.mul hf.differentiableAt.hasFDerivAt

theorem normalized (T : Tri D) (s : Symmetric T) {g : Ambient} (h : Normalized g) :
    Normalized (pulled T g) := by
  let Φ := LongShear.chart T
  let k := fun i => LongShear.slope T (axis i)
  have kA (i) := LongShear.slopeA T (axis i) (0:Z)
  have hT := pullA T h.transverseA
  have hM (i) := pullA T (h.mixedA i)
  have hG (i j) := pullA T (h.tangentA i j)
  have flat {f : Z → ℝ} (hf : AnalyticAt ℝ f 0) (d : fderiv ℝ f 0 = 0) :
      HasFDerivAt (f ∘ Φ) (0 : Z →L[ℝ] ℝ) 0 :=
    (dchart T s hf).trans d ▸ (pullA T hf).differentiableAt.hasFDerivAt
  have expression (i j) : (pulled T g).tangent i j = (g.tangent i j ∘ Φ) -
      k i * (g.mixed j ∘ Φ) - k j * (g.mixed i ∘ Φ) + k i * (k j * (g.transverse ∘ Φ)) := by
    funext z
    simp only [pulled,LongShear.pulledTangent,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      Function.comp_apply,Φ,k,mul_assoc]
  constructor
  · intro i j
    rw [expression]
    exact (((hG i j).sub ((kA i).mul (hM j))).sub ((kA j).mul (hM i))).add ((kA i).mul ((kA j).mul hT))
  · intro i
    exact (hM i).sub ((kA i).mul hT)
  · exact hT
  · intro i j
    simp [pulled,LongShear.pulledTangent,LongShear.slope_zero T s,h.tangent0]
  · intro i
    simp [pulled,LongShear.pulledMixed,LongShear.slope_zero T s,h.mixed0]
  · simpa [pulled] using h.transverse0
  · intro i j
    rw [expression]
    have dh := ((((flat (h.tangentA i j) (h.tangentD i j)).sub
      (multiplied_slope T s i (hM j))).sub (multiplied_slope T s j (hM i))).add
      (multiplied_slope T s i ((kA j).mul hT))).fderiv
    simpa using dh
  · intro i
    have dh := ((flat (h.mixedA i) (h.mixedD i)).sub (multiplied_slope T s i hT)).fderiv
    simpa using dh
  · exact (flat h.transverseA h.transverseD).fderiv

theorem tangent_second (T : Tri D) (s : Symmetric T) {g : Ambient} (h : Normalized g)
    (i j : Fin 2) (a b : Z) :
    dir a (dir b ((pulled T g).tangent i j)) 0 = dir a (dir b (g.tangent i j)) 0 := by
  let Φ := LongShear.chart T
  let k (i : Fin 2) := LongShear.slope T (axis i)
  let u := g.tangent i j ∘ Φ
  let v := g.mixed i ∘ Φ
  let w := g.mixed j ∘ Φ
  let t := g.transverse ∘ Φ
  have uA := pullA T (h.tangentA i j)
  have vA := pullA T (h.mixedA i)
  have wA := pullA T (h.mixedA j)
  have tA := pullA T h.transverseA
  have kA (l) := LongShear.slopeA T (axis l) (0:Z)
  have kv (l) : k l 0 = 0 := LongShear.slope_zero T s _
  have vanish (l : Fin 2) {f : Z → ℝ} (hf : AnalyticAt ℝ f 0) (f₀ : f 0 = 0) :
      dir a (dir b (k l*f)) 0 = 0 :=
    product_flat (kA l) hf (kv l) (LongSurfaceCoordinates.slopeF s _) f₀ a b
  have rewrite' : (pulled T g).tangent i j = u - k i*w - k j*v + k i*(k j*t) := by
    funext z
    simp [pulled,LongShear.pulledTangent,u,v,w,t,k,Φ,mul_assoc]
  rw [rewrite',ddadd ((uA.sub ((kA i).mul wA)).sub ((kA j).mul vA)) ((kA i).mul ((kA j).mul tA)),
    ddsub (uA.sub ((kA i).mul wA)) ((kA j).mul vA),ddsub uA ((kA i).mul wA)]
  rw [vanish i wA (by simp [w,Φ,h.mixed0]),vanish j vA (by simp [v,Φ,h.mixed0]),
    vanish i ((kA j).mul tA) (by simp [LongShear.slope_zero T s])]
  simpa using LongSurfaceCoordinates.second0 T s (h.tangentA i j) a b

theorem trace_second {f : Z → ℝ} (h : AnalyticAt ℝ f 0) (a b : D) :
    dir a (dir b (trace f)) 0 = dir (a,0) (dir (b,0) f) 0 := by
  let I : D →L[ℝ] Z := (ContinuousLinearMap.id ℝ D).prod 0
  have hi : AnalyticAt ℝ f (I 0) := by simpa using h
  have eq : dir b (trace f) =ᶠ[𝓝 0] trace (dir (b,0) f) := by
    filter_upwards [I.continuous.continuousAt.tendsto.eventually hi.eventually_analyticAt] with p hp
    change fderiv ℝ (f ∘ I) p b = _
    rw [fderiv_comp _ hp.differentiableAt I.differentiableAt,I.fderiv]
    rfl
  exact (congrArg (fun L : D →L[ℝ] ℝ => L a) eq.fderiv_eq).trans
    (congrArg (fun L : D →L[ℝ] ℝ => L a) (LongThreeMetric.traceD (dirA h (b,0))))

theorem curvature_formula (g : Metric) (h : g.analytic 0) : g.curvature 0 =
    (dir dt (dir dx g.xt) 0 + dir dt (dir dx g.xt) 0 - dir dt (dir dt g.xx) 0)/2 -
    dir dx (dir dx g.tt) 0/2 := by
  let f := dir dx g.xt + dir dx g.xt - dir dt g.xx
  have fA := ((dirA h.2.1 dx).add (dirA h.2.1 dx)).sub (dirA h.1 dt)
  have d : dir dt g.gamma 0 = dir dt f 0 / 2 := by
    have hf : g.gamma = f * fun _ => (2:ℝ)⁻¹ := by funext z; simp [Metric.gamma,LongShear.gamma,f,dx,dt,LongShear.sp,LongShear.tm,div_eq_mul_inv]
    rw [hf,dmul fA analyticAt_const]
    simp [dir,div_eq_mul_inv,f]
  rw [Metric.curvature,d,dsub ((dirA h.2.1 dx).add (dirA h.2.1 dx)) (dirA h.1 dt),
    dadd (dirA h.2.1 dx) (dirA h.2.1 dx)]

theorem slice_curvature (T : Tri D) (s : Symmetric T) {g : Ambient} (h : Normalized g) :
    (pulled T g).slice.curvature 0 = g.slice.curvature 0 := by
  have ht := normalized T s h
  have an {q : Ambient} (v : Normalized q) : q.slice.analytic 0 :=
    ⟨traceA (v.tangentA 0 0),traceA (v.tangentA 0 1),traceA (v.tangentA 1 1)⟩
  have eq (i j : Fin 2) (a b : D) :
      dir a (dir b (trace ((pulled T g).tangent i j))) 0 = dir a (dir b (trace (g.tangent i j))) 0 :=
    (trace_second (ht.tangentA i j) a b).trans
      ((tangent_second T s h i j _ _).trans (trace_second (h.tangentA i j) a b).symm)
  rw [curvature_formula _ (an ht),curvature_formula _ (an h)]
  change (_ + _ - _)/2 - _/2 = (_ + _ - _)/2 - _/2
  simp only [Ambient.slice,eq]

end
end Conformal49.LongThreePullback
