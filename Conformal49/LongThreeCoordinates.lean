import Conformal49.LongThreeRealization
import Conformal49.LongThreeCKCoordinates

/-! Return from the adapted cubic coordinates to the given metric in
dimension three. The normal Gauss equations and all centre jets transfer. -/
namespace Conformal49.LongThreeCoordinates
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeCK LongThreeEquation LongThreeEvolution
open LongThreePullback (pulled normalized)
open LongThreeNormalize (form mixed MixedGauss)
open LongThreeRealization (Realized NormalGauss)
open LongThreeSurfaceData (normal3 tangent transverse)
open LongCubic (Tri Symmetric cubic)
open LongSurfaceCK (D)
open Schlafli.DirectionalJetWords (dir)
open scoped ContDiff Topology

private theorem neg_sym {T : Tri D} (s : Symmetric T) : Symmetric (-T) :=
  ⟨fun a b c => by simp [s.first a b c],fun a b c => by simp [s.last a b c]⟩

theorem pull_sym (T : Tri D) (g : Ambient) (sym : ∀ i j, g.tangent i j = g.tangent j i) (i j : I) :
    (pulled T g).tangent i j = (pulled T g).tangent j i := by
  funext z
  simp only [pulled,LongShear.pulledTangent,sym i j]
  ring

private theorem vertical {f : Z → ℝ} (ha : AnalyticAt ℝ f 0) :
    HasDerivAt (fun τ : ℝ => f (0,τ)) (dir t f 0) 0 :=
  ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun τ : ℝ => ((0:D),τ)) 0
    ((hasDerivAt_const (0:ℝ) (0:D)).prodMk (hasDerivAt_id (0:ℝ)))

theorem curvature_invariant (T : Tri D) (s : Symmetric T) (g : Ambient) (h : Normalized g) (i j : I) :
    curvature (pulled T g) i j 0 = curvature g i j 0 := by
  have h0 := analytic_normalized h
  have hT := analytic_normalized (normalized T s h)
  have line : AnalyticAt ℝ (fun τ : ℝ => ((0:D),τ)) 0 := analyticAt_const.prod analyticAt_id
  have near : ∀ᶠ τ : ℝ in 𝓝 0, analytic g (0,τ) := line.continuousAt.tendsto.eventually (analytic_near h0)
  have eq : (fun τ : ℝ => (pulled T g).gamma i j (0,τ)) =ᶠ[𝓝 0] fun τ => g.gamma i j (0,τ) := by
    filter_upwards [near] with τ hh
    have fixed : LongShear.chart T ((0:D),τ) = (0,τ) := by simp [LongShear.chart,cubic]
    have gp : analytic g (LongShear.chart T ((0:D),τ)) := fixed.symm ▸ hh
    have H := LongShear.transform T s (axis i) (axis j)
      (gp.1 i j) (gp.2.1 i) (gp.2.1 j) gp.2.2
    change LongShear.transformed T (axis i) (axis j) (g.tangent i j) (g.mixed i) (g.mixed j) g.transverse (0,τ) = _
    simpa [fixed,LongShear.slope,LongCubic.first T s,Ambient.gamma] using H
  have eqΓ := (vertical (gamma_analytic _ hT i j)).deriv.symm.trans
    (eq.deriv_eq.trans (vertical (gamma_analytic _ h0 i j)).deriv)
  exact congrArg₂ (fun a b : ℝ => a-b/2) eqΓ
    (LongSurfaceCoordinates.second0 T s h.transverseA (sp i) (sp j))

theorem isometry_original (T : Tri D) (s : Symmetric T) (g : Ambient) {n : ℕ}
    {F : Z → Vec n} {z : Z} (fa : AnalyticAt ℝ F (LongShear.chart (-T) z))
    (iso : IsometryAt (pulled T g) F (LongShear.chart (-T) z)) :
    IsometryAt g (F ∘ LongShear.chart (-T)) z := by
  let y := LongShear.chart (-T) z
  let k (i : I) := LongShear.slope T (axis i) y
  have inv : LongShear.chart T y = z := by
    ext <;> simp [y,LongShear.chart,cubic,neg_div]
  have neg (i) : LongShear.slope (-T) (sp i).1 z = -k i := by
    simp [LongShear.slope,LongCubic.first (-T) (neg_sym s),k,y,LongShear.chart,LongCubic.first T s,sp,neg_div]
  have zero : LongShear.slope (-T) t.1 z = 0 := by
    simp [LongShear.slope,LongCubic.first (-T) (neg_sym s),t]
  have time : dir t (F ∘ LongShear.chart (-T)) z = dir t F y := by
    rw [LongSurfaceCoordinates.chain (-T) fa t,zero,zero_smul,sub_zero]
  have spatial (i) : dir (sp i) (F ∘ LongShear.chart (-T)) z = dir (sp i) F y + k i • dir t F y := by
    rw [LongSurfaceCoordinates.chain (-T) fa (sp i),neg,neg_smul,sub_neg_eq_add]
    rfl
  change IsometryAt (pulled T g) F y at iso
  have tt : dir t F y ⬝ᵥ dir t F y = g.transverse z := by
    simpa only [pulled,Function.comp_apply,inv] using iso.1
  have st (i) : dir (sp i) F y ⬝ᵥ dir t F y = g.mixed i z - k i * g.transverse z := by
    simpa only [pulled,LongShear.pulledMixed,inv] using iso.2.1 i
  have ts (i) := (dotProduct_comm (dir t F y) (dir (sp i) F y)).trans (st i)
  have ss (i j) : dir (sp i) F y ⬝ᵥ dir (sp j) F y =
      g.tangent i j z - k i*g.mixed j z - k j*g.mixed i z + k i*k j*g.transverse z := by
    simpa only [pulled,LongShear.pulledTangent,inv] using iso.2.2 i j
  refine ⟨time ▸ tt,?_,?_⟩
  · intro i
    rw [time,spatial i,add_dotProduct,smul_dotProduct,smul_eq_mul,st,tt]
    ring
  · intro i j
    rw [spatial i,spatial j]
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,ss,st,ts,tt]
    ring

theorem undo (T : Tri D) (s : Symmetric T) (g : Ambient) {m : ℕ} (B K L P Q R : Vec m)
    (H : Realized (pulled T g) B K L P Q R) : Realized g B K L P Q R := by
  obtain ⟨U,F,op,z,fa,_,iso,f₀,fx,ft,fxx,fxt,ftt⟩ := H
  let Φ := LongShear.chart (-T)
  have ΦA := LongShear.chartA (-T)
  have Φ₀ : Φ 0 = 0 := LongShear.origin _
  let S := Φ ⁻¹' U
  have os : IsOpen S := op.preimage (continuous_iff_continuousAt.mpr fun p => (ΦA p).continuousAt)
  have zs : (0:Z) ∈ S := show Φ 0 ∈ U from Φ₀.symm ▸ z
  have ga (p) (hp : p ∈ S) : AnalyticAt ℝ (F ∘ Φ) p := (fa _ hp).comp (ΦA p)
  have first (a) := LongSurfaceCoordinates.first0 (-T) (neg_sym s) (fa 0 z) a
  have second (a b) := LongSurfaceCoordinates.second0 (-T) (neg_sym s) (fa 0 z) a b
  have dx (i) := (first (sp i)).trans (fx i)
  have dt := (first t).trans ft
  obtain ⟨W,sub,ow,zw,emb⟩ := Schlafli.FourConformalLocal.embedding_near os zs
    (fun p hp => (ga p hp).contDiffAt.contDiffWithinAt) (LongThreeRealization.differential_injective dx dt)
  exact ⟨W,F ∘ Φ,ow,zw,fun p hp => ga p (sub hp),emb,fun p hp => isometry_original T s g (fa _ (sub hp))
    (iso _ (sub hp)),(congrArg F Φ₀).trans f₀,dx,dt,fun i j => (second (sp i) (sp j)).trans (fxx i j),
    fun i => (second (sp i) t).trans (fxt i),(second t t).trans ftt⟩

/-- The three-dimensional case of Long's prescribed-jet induction in the
original coordinates. The only PDE inputs are two instances of the same
zero-initial-data quasilinear Cauchy theorem. -/
theorem three {m : ℕ}
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec (m+2)))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (State (Vec (m+3)))))
    (g : Ambient) (B K L P Q R : Vec m) (h : Normalized g) (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (rank : Function.Injective (LongThreeInitial.normals B K L).mulVec)
    (gauss : g.slice.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K) (mg : MixedGauss g B K L P Q)
    (ng : NormalGauss g B K L P Q R) : Realized g B K L P Q R := by
  obtain ⟨T,s,a,prep⟩ := LongThreeNormalize.prepare_original (LongSurfaceCK.first_of_zero_data ck₁)
    g B K L P Q h sym rank gauss mg
  have ng' : NormalGauss (pulled T g) B K L P Q R := fun i j => (curvature_invariant T s g h i j).trans (ng i j)
  exact undo T s g B K L P Q R (LongThreeRealization.realize_prepared (normal_of_first (first_of_zero_data ck₂))
    _ a.normal (pull_sym T g sym) B K L P Q R rank ng' prep)

end
end Conformal49.LongThreeCoordinates
