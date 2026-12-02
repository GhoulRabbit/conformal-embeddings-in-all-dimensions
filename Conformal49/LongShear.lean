import Conformal49.LongCubic
import Conformal49.LongSurfaceData

/-! Effect of the cubic shear on the first-kind Christoffel symbol.
The transformed symbol is computed by differentiating the metric
pullback itself. All statements are germ-local. -/
namespace Conformal49.LongShear
noncomputable section
open Filter LongCubic Schlafli.DirectionalJetWords
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev D (E : Type*) := E × ℝ
abbrev Field (E : Type*) := D E → ℝ
def sp (a : E) : D E := (a,0)
def tm : D E := (0,1)
def chart (T : Tri E) (z : D E) : D E := (z.1,z.2 - cubic T z.1)
def slope (T : Tri E) (a : E) (z : D E) : ℝ := dir a (cubic T) z.1

def gamma (ab at' bt : Field E) (a b : E) (z : D E) : ℝ :=
  (dir (sp a) bt z + dir (sp b) at' z - dir tm ab z) / 2

def pulledMixed (T : Tri E) (a : E) (at' tt : Field E) (z : D E) :=
  at' (chart T z) - slope T a z * tt (chart T z)

def pulledTangent (T : Tri E) (a b : E) (ab at' bt tt : Field E) (z : D E) :=
  ab (chart T z) - slope T a z * bt (chart T z) - slope T b z * at' (chart T z)
    + (slope T a z * slope T b z) * tt (chart T z)

private theorem dA {f : D E → ℝ} {p : D E} (hf : AnalyticAt ℝ f p) (v : D E) :
    AnalyticAt ℝ (dir v f) p := ((hf.fderiv.contDiffAt).clm_apply contDiffAt_const).analyticAt

theorem chartA (T : Tri E) (p : D E) : AnalyticAt ℝ (chart T) p :=
  (contDiff_fst.contDiffAt.analyticAt).prod
    (contDiff_snd.contDiffAt.analyticAt.sub ((analytic_cubic T p.1).comp contDiff_fst.contDiffAt.analyticAt))

theorem slopeA (T : Tri E) (a : E) (p : D E) : AnalyticAt ℝ (slope T a) p := by
  have h : AnalyticAt ℝ (dir a (cubic T)) p.1 :=
    (((analytic_cubic T p.1).fderiv.contDiffAt).clm_apply contDiffAt_const).analyticAt
  exact h.comp contDiff_fst.contDiffAt.analyticAt

theorem dchart (T : Tri E) (v p : D E) :
    dir v (chart T) p = (v.1,v.2-dir v.1 (cubic T) p.1) := by
  let fst' := ContinuousLinearMap.fst ℝ E ℝ
  let snd' := ContinuousLinearMap.snd ℝ E ℝ
  have h := (ContinuousLinearMap.hasFDerivAt fst' (x:=p)).prodMk
    ((ContinuousLinearMap.hasFDerivAt snd' (x:=p)).sub
      (((analytic_cubic T p.1).differentiableAt.hasFDerivAt).comp p fst'.hasFDerivAt))
  exact congrArg (fun L : D E →L[ℝ] D E => L v) h.fderiv

private theorem pull_sp (T : Tri E) (a : E) {f : Field E} {p : D E}
    (hf : AnalyticAt ℝ f (chart T p)) :
    dir (sp a) (fun z => f (chart T z)) p =
      dir (sp a) f (chart T p) - slope T a p * dir tm f (chart T p) := by
  have h := hf.differentiableAt.hasFDerivAt.comp p (chartA T p).differentiableAt.hasFDerivAt
  change fderiv ℝ (f ∘ chart T) p (sp a) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (chart T p) (dir (sp a) (chart T) p) = _
  rw [dchart, show ((sp a).1,(sp a).2-dir (sp a).1 (cubic T) p.1) =
      sp a - slope T a p • (tm : D E) by simp [sp,slope,tm]]
  simp [dir]

private theorem pull_tm (T : Tri E) {f : Field E} {p : D E} (hf : AnalyticAt ℝ f (chart T p)) :
    dir tm (fun z => f (chart T z)) p = dir tm f (chart T p) := by
  have h := hf.differentiableAt.hasFDerivAt.comp p (chartA T p).differentiableAt.hasFDerivAt
  change fderiv ℝ (f ∘ chart T) p tm = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (chart T p) (dir tm (chart T) p) = _
  rw [dchart]
  simp [tm,dir]

theorem slope_rate (T : Tri E) (s : Symmetric T) (a : E) (v p : D E) :
    dir v (slope T a) p = T a v.1 p.1 := by
  have hd : AnalyticAt ℝ (dir a (cubic T)) p.1 :=
    (((analytic_cubic T p.1).fderiv.contDiffAt).clm_apply contDiffAt_const).analyticAt
  change fderiv ℝ ((dir a (cubic T)) ∘ Prod.fst) p v = _
  rw [fderiv_comp p hd.differentiableAt differentiableAt_fst,ContinuousLinearMap.comp_apply,fderiv_fst]
  exact congrFun (second T s a v.1) p.1

private theorem plusD (v : D E) {f g : Field E} {p : D E}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    dir v (fun y => f y + g y) p = dir v f p + dir v g p := by
  simp [dir,fderiv_add hf.differentiableAt hg.differentiableAt]

private theorem minusD (v : D E) {f g : Field E} {p : D E}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    dir v (fun y => f y - g y) p = dir v f p - dir v g p := by
  simp [dir,fderiv_sub hf.differentiableAt hg.differentiableAt]

private theorem timesD (v : D E) {f g : Field E} {p : D E}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    dir v (fun y => f y * g y) p = dir v f p * g p + f p * dir v g p := by
  simp [dir,fderiv_mul hf.differentiableAt hg.differentiableAt,mul_comm,add_comm]

private theorem mixed_rate (T : Tri E) (s : Symmetric T) (a b : E) {bt tt : Field E} {p : D E}
    (hb : AnalyticAt ℝ bt (chart T p)) (ht : AnalyticAt ℝ tt (chart T p)) :
    dir (sp a) (pulledMixed T b bt tt) p = dir (sp a) bt (chart T p) -
      slope T a p * dir tm bt (chart T p) -
      (T b a p.1 * tt (chart T p) + slope T b p *
        (dir (sp a) tt (chart T p) - slope T a p * dir tm tt (chart T p))) := by
  have S := slopeA T b p
  have P := chartA T p
  unfold pulledMixed
  erw [minusD (sp a) (hb.comp P) (S.mul (ht.comp P)),timesD (sp a) S (ht.comp P),
    pull_sp T a hb,pull_sp T a ht,slope_rate T s]
  rfl

private theorem tangent_time (T : Tri E) (s : Symmetric T) (a b : E) {ab at' bt tt : Field E}
    {p : D E} (hh : AnalyticAt ℝ ab (chart T p)) (ha : AnalyticAt ℝ at' (chart T p))
    (hb : AnalyticAt ℝ bt (chart T p)) (ht : AnalyticAt ℝ tt (chart T p)) :
    dir tm (pulledTangent T a b ab at' bt tt) p = dir tm ab (chart T p) -
      slope T a p * dir tm bt (chart T p) - slope T b p * dir tm at' (chart T p) +
      (slope T a p * slope T b p) * dir tm tt (chart T p) := by
  have P := chartA T p
  have A := slopeA T a p
  have B := slopeA T b p
  unfold pulledTangent
  erw [plusD tm (((hh.comp P).sub (A.mul (hb.comp P))).sub (B.mul (ha.comp P)))
      ((A.mul B).mul (ht.comp P)),minusD _ ((hh.comp P).sub (A.mul (hb.comp P))) (B.mul (ha.comp P)),
    minusD _ (hh.comp P) (A.mul (hb.comp P)),timesD _ A (hb.comp P),timesD _ B (ha.comp P),
    timesD _ (A.mul B) (ht.comp P),timesD _ A B,pull_tm T hh,pull_tm T ha,pull_tm T hb,
    pull_tm T ht,slope_rate T s,slope_rate T s]
  simp [tm]

def transformed (T : Tri E) (a b : E) (ab at' bt tt : Field E) :=
  gamma (pulledTangent T a b ab at' bt tt) (pulledMixed T a at' tt) (pulledMixed T b bt tt) a b

/-- Transformation calculated from the derivatives of the three pulled-back
metric entries. The only unpaired second derivative of the coordinate change
multiplies the original tt entry. -/
theorem transform (T : Tri E) (s : Symmetric T) (a b : E) {ab at' bt tt : Field E}
    {p : D E} (hh : AnalyticAt ℝ ab (chart T p)) (ha : AnalyticAt ℝ at' (chart T p))
    (hb : AnalyticAt ℝ bt (chart T p)) (ht : AnalyticAt ℝ tt (chart T p)) :
    transformed T a b ab at' bt tt p = gamma ab at' bt a b (chart T p) -
      T a b p.1 * tt (chart T p) -
      (slope T b p * dir (sp a) tt (chart T p) + slope T a p * dir (sp b) tt (chart T p) -
        slope T a p * (slope T b p * dir tm tt (chart T p))) / 2 := by
  unfold transformed gamma
  rw [mixed_rate T s a b hb ht,mixed_rate T s b a ha ht,tangent_time T s a b hh ha hb ht,s.first b a p.1]
  ring

@[simp] theorem origin (T : Tri E) : chart T 0 = 0 := by simp [chart,cubic]

@[simp] theorem slope_zero (T : Tri E) (s : Symmetric T) (a : E) : slope T a 0 = 0 := by
  simp [slope,first T s]

theorem normalization (T : Tri E) (s : Symmetric T) (a b c : E) {ab at' bt tt : Field E}
    (hh : AnalyticAt ℝ ab 0) (ha : AnalyticAt ℝ at' 0) (hb : AnalyticAt ℝ bt 0)
    (ht : AnalyticAt ℝ tt 0) (unit : tt 0 = 1) :
    dir (sp c) (transformed T a b ab at' bt tt) 0 = dir (sp c) (gamma ab at' bt a b) 0 - T a b c := by
  let P := chart T
  have p0 : P 0 = 0 := origin T
  have pA := chartA T (0 : D E)
  have pull0 {f : Field E} (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ f (P 0) := by rwa [p0]
  have pull {f : Field E} (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (fun y => f (P y)) 0 := by
    exact (pull0 hf).comp (f:=P) pA
  have near {f : Field E} (hf : AnalyticAt ℝ f 0) : ∀ᶠ y in 𝓝 (0 : D E), AnalyticAt ℝ f (P y) := by
    exact pA.continuousAt.tendsto.eventually (pull0 hf).eventually_analyticAt
  let G := gamma ab at' bt a b
  let A := slope T a
  let B := slope T b
  let Q := fun z : D E => T a b z.1
  have qa : AnalyticAt ℝ Q 0 := ((T a b).analyticAt (0:E)).comp (f:=fun y : D E => y.1)
    (contDiff_fst.contDiffAt.analyticAt : AnalyticAt ℝ (Prod.fst : D E → E) 0)
  have ga : AnalyticAt ℝ G 0 := (((dA hb (sp a)).add (dA ha (sp b))).sub (dA hh tm)).div
    analyticAt_const (by norm_num)
  let k := fun z => B z * dir (sp a) tt (P z) + A z * dir (sp b) tt (P z) -
    A z * (B z * dir tm tt (P z))
  have aA := slopeA T a (0 : D E)
  have bA := slopeA T b (0 : D E)
  have fA := pull (dA ht (sp a))
  have fB := pull (dA ht (sp b))
  have fT := pull (dA ht tm)
  have ka : AnalyticAt ℝ k 0 := ((bA.mul fA).add (aA.mul fB)).sub (aA.mul (bA.mul fT))
  have zeroProd (v : E) {f : Field E} (hf : AnalyticAt ℝ f 0) :
      dir (sp c) (fun y => slope T v y * f y) 0 = 0 := by
    rw [timesD _ (slopeA T v 0) hf,slope_rate T s,slope_zero T s]
    simp
  have dk : dir (sp c) k 0 = 0 := by
    unfold k
    erw [minusD (sp c) ((bA.mul fA).add (aA.mul fB)) (aA.mul (bA.mul fT)),
      plusD _ (bA.mul fA) (aA.mul fB),zeroProd b fA,zeroProd a fB,zeroProd a (bA.mul fT)]
    norm_num
  have eqn : transformed T a b ab at' bt tt =ᶠ[𝓝 (0:D E)]
      fun y => G (P y) - Q y * tt (P y) - k y * (2:ℝ)⁻¹ := by
    filter_upwards [near hh,near ha,near hb,near ht] with y h₁ h₂ h₃ h₄
    simpa only [P,G,Q,A,B,k,div_eq_mul_inv] using transform T s a b h₁ h₂ h₃ h₄
  have dQ : dir (sp c) Q 0 = T a b c := by
    change fderiv ℝ ((T a b) ∘ Prod.fst) 0 (sp c) = _
    rw [fderiv_comp _ (T a b).differentiableAt differentiableAt_fst,(T a b).fderiv,fderiv_fst]
    rfl
  have reduced := congrArg (fun L : D E →L[ℝ] ℝ => L (sp c)) (eqn.fderiv_eq (𝕜:=ℝ))
  change dir (sp c) (transformed T a b ab at' bt tt) 0 = dir (sp c) _ 0 at reduced
  erw [reduced,minusD (sp c) ((pull ga).sub (qa.mul (pull ht))) (ka.mul analyticAt_const),
    minusD _ (pull ga) (qa.mul (pull ht)),timesD _ qa (pull ht),
    timesD _ ka analyticAt_const,dk,dQ,pull_sp T c (pull0 ga),slope_zero T s]
  simp [P,G,Q,p0,unit,dir]

private def scalarTensor (k : ℝ) : Tri ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (k • ContinuousLinearMap.id ℝ ℝ))

theorem scalar_symmetric (k : ℝ) : Symmetric (scalarTensor k) := by
  constructor <;> intro a b c <;> simp [scalarTensor,mul_comm,mul_left_comm,mul_assoc]

section Flag
variable {d m : ℕ}

/-- Gradient of the first-kind symbol in the actual source coordinates. -/
def gammaGradient (g : Fin d → Fin d → Field (X d)) (mixed : Fin d → Field (X d))
    (a b c : Fin d) : ℝ :=
  dir (sp (LongCubic.axis c)) (gamma (g a b) (mixed a) (mixed b) (LongCubic.axis a) (LongCubic.axis b)) 0

def normalPair (B : Fin d → Fin d → Fin m → ℝ) (K : Fin d → Fin m → ℝ)
    (a b c : Fin d) := ∑ i, B a b i * K c i

/-- A single coordinate change fits all components of the prescribed mixed
jet. The curvature hypothesis is the mixed Gauss equation in normalized
coordinates written as the difference of two first-kind symbol derivatives.
The construction applies to the three-dimensional flag as well as the
four-dimensional Cauchy hypersurface. -/
theorem fit_mixed_jet (g : Fin d → Fin d → Field (X d)) (mixed : Fin d → Field (X d))
    (tt : Field (X d)) (B : Fin d → Fin d → Fin m → ℝ) (K : Fin d → Fin m → ℝ)
    (hg : ∀ a b, AnalyticAt ℝ (g a b) 0) (hm : ∀ a, AnalyticAt ℝ (mixed a) 0)
    (ht : AnalyticAt ℝ tt 0) (tt0 : tt 0 = 1) (gs : ∀ a b, g a b = g b a)
    (bs : ∀ a b, B a b = B b a)
    (gauss : ∀ a b c, gammaGradient g mixed a b c - gammaGradient g mixed c b a =
      normalPair B K a b c - normalPair B K c b a) :
    ∃ T : Tri (X d), Symmetric T ∧
      (∀ p, AnalyticAt ℝ (chart T) p) ∧
      (∃ inv : D (X d) → D (X d), (∀ p, AnalyticAt ℝ inv p) ∧
        Function.LeftInverse inv (chart T) ∧ Function.RightInverse inv (chart T)) ∧
      ∀ a b c, dir (sp (LongCubic.axis c))
        (transformed T (LongCubic.axis a) (LongCubic.axis b) (g a b) (mixed a) (mixed b) tt) 0 =
        normalPair B K a b c := by
  let t := fun a b c => gammaGradient g mixed a b c - normalPair B K a b c
  have firstSwap (a b c : Fin d) : t a b c = t b a c := by
    have same : gamma (g a b) (mixed a) (mixed b) (LongCubic.axis a) (LongCubic.axis b) =
        gamma (g b a) (mixed b) (mixed a) (LongCubic.axis b) (LongCubic.axis a) := by
      funext z; simp only [gamma,gs a b,add_comm]
    simp only [t,gammaGradient,same,normalPair,bs a b]
  have outer (a b c : Fin d) : t a b c = t c b a := by
    dsimp only [t]; linarith only [gauss a b c]
  have lastSwap (a b c : Fin d) : t a b c = t a c b :=
    (firstSwap a b c).trans ((outer b a c).trans (firstSwap c a b))
  let T := tensor t
  have s := symmetric_tensor t firstSwap lastSwap
  let inv := fun p : D (X d) => (p.1,p.2 + cubic T p.1)
  have invA (p : D (X d)) : AnalyticAt ℝ inv p :=
    contDiff_fst.contDiffAt.analyticAt.prod (contDiff_snd.contDiffAt.analyticAt.add
      ((analytic_cubic T p.1).comp contDiff_fst.contDiffAt.analyticAt))
  refine ⟨T,s,chartA T,⟨inv,invA,?_,?_⟩,?_⟩
  · intro p; simp [inv,chart]
  · intro p; simp [inv,chart]
  · intro a b c
    rw [normalization T s _ _ _ (hg a b) (hm a) (hm b) ht tt0]
    change gammaGradient g mixed a b c - tensor t (LongCubic.axis a) (LongCubic.axis b) (LongCubic.axis c) = _
    rw [on_axes]
    dsimp only [t]
    ring

end Flag

def surfaceCorrection {m : ℕ} (ab at' : Field ℝ) (B K : Fin m → ℝ) : Tri ℝ :=
  scalarTensor (dir (sp 1) (gamma ab at' at' 1 1) 0 - ∑ i, B i * K i)

private theorem traceD {f : Field ℝ} (hf : AnalyticAt ℝ f 0) :
    HasDerivAt (fun t : ℝ => f (t,0)) (dir (sp 1) f 0) 0 :=
  hf.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => (t,(0:ℝ))) 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))

/-- From an actual normalized analytic surface metric to position and
velocity on its initial curve. The derivative of the Christoffel symbol
is computed from the input metric and is corrected by the prescribed
cubic, rather than imposed as an additional compatibility hypothesis. -/
theorem initial_line_from_metric {m : ℕ} (ab at' tt : Field ℝ) (B K : Fin m → ℝ)
    (hn : B ≠ 0) (hab : AnalyticAt ℝ ab 0) (hat : AnalyticAt ℝ at' 0) (htt : AnalyticAt ℝ tt 0)
    (ab0 : ab 0 = 1) (at0 : at' 0 = 0) (tt0 : tt 0 = 1)
    (dab : fderiv ℝ ab 0 = 0) (dat : fderiv ℝ at' 0 = 0) (dtt : fderiv ℝ tt 0 = 0) :
    let T := surfaceCorrection ab at' B K
    LongSurfaceData.InitialLine (fun t => pulledTangent T 1 1 ab at' at' tt (t,0))
      (fun t => pulledMixed T 1 at' tt (t,0)) (fun t => tt (chart T (t,0)))
      (fun t => transformed T 1 1 ab at' at' tt (t,0)) B K := by
  let T := surfaceCorrection ab at' B K
  have s : Symmetric T := scalar_symmetric _
  have tr : AnalyticAt ℝ (fun t : ℝ => (t,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  have P := chartA T (0 : D ℝ)
  have atOrigin {f : Field ℝ} (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ f (chart T 0) := by rwa [origin]
  have pull {f : Field ℝ} (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (fun z => f (chart T z)) 0 :=
    (atOrigin hf).comp P
  have A := slopeA T 1 (0 : D ℝ)
  have pa : AnalyticAt ℝ (pulledTangent T 1 1 ab at' at' tt) 0 :=
    (((pull hab).sub (A.mul (pull hat))).sub (A.mul (pull hat))).add ((A.mul A).mul (pull htt))
  have ma : AnalyticAt ℝ (pulledMixed T 1 at' tt) 0 := (pull hat).sub (A.mul (pull htt))
  have ga : AnalyticAt ℝ (transformed T 1 1 ab at' at' tt) 0 :=
    (((dA ma (sp 1)).add (dA ma (sp 1))).sub (dA pa tm)).div analyticAt_const (by norm_num)
  have sourceZero : gamma ab at' at' 1 1 0 = 0 := by simp [gamma,dir,dab,dat]
  have gv : transformed T 1 1 ab at' at' tt 0 = 0 := by
    rw [transform T s 1 1 (atOrigin hab) (atOrigin hat) (atOrigin hat) (atOrigin htt)]
    simp [origin,slope_zero T s,sourceZero]
  have dr {f : Field ℝ} (hf : AnalyticAt ℝ f 0) (df : fderiv ℝ f 0 = 0) :
      HasDerivAt (fun t : ℝ => f (chart T (t,0))) 0 0 := by
    have e := traceD (pull hf)
    rw [pull_sp T 1 (atOrigin hf),slope_zero T s,origin,dir,df] at e
    simpa using e
  have ds : HasDerivAt (fun t : ℝ => slope T 1 (t,0)) 0 0 := by
    have e := traceD A
    rw [slope_rate T s] at e
    simpa using e
  have dh := dr htt dtt
  have dm := dr hat dat
  have dx := dr hab dab
  have dG := traceD ga
  rw [normalization T s 1 1 1 hab hat hat htt tt0] at dG
  have normalized : dir (sp 1) (gamma ab at' at' 1 1) 0 - T 1 1 1 = ∑ i, B i * K i := by
    simp [T,surfaceCorrection,scalarTensor]
  rw [normalized] at dG
  have restrict {f : Field ℝ} (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (fun t : ℝ => f (t,0)) 0 :=
    hf.comp (f:=fun t : ℝ => (t,(0:ℝ))) tr
  apply LongSurfaceData.initial_line _ _ _ _ B K hn (restrict pa) (restrict ma) (restrict (pull htt)) (restrict ga)
  · change pulledTangent T 1 1 ab at' at' tt 0 = 1
    simp [pulledTangent,origin,slope_zero T s,ab0]
  · change pulledMixed T 1 at' tt 0 = 0
    simp [pulledMixed,origin,slope_zero T s,at0]
  · change tt (chart T 0) = 1
    simpa only [origin] using tt0
  · exact gv
  · simpa [pulledTangent] using (((dx.sub (ds.mul dm)).sub (ds.mul dm)).add ((ds.mul ds).mul dh))
  · simpa [pulledMixed] using dm.sub (ds.mul dh)
  · exact dh
  · exact dG

end
end Conformal49.LongShear
