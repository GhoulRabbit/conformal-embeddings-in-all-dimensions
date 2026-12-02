import Conformal49.CharacteristicRoot
import Conformal49.CharacteristicTransport

/-! Exact scalar factorization at a simple characteristic of the metric pencil. -/
namespace Conformal49.CharacteristicFactor
open Set Filter Matrix Schlafli Schlafli.FourSymbolStability
open CharacteristicReduction CharacteristicRoot
open scoped Topology ContDiff

noncomputable section
abbrev Triple := Parameters × ℝ × ℝ

/-- An analytic divided difference in the scalar variable, defined on the diagonal as well. -/
private def DiffQuot (f : Parameters × ℝ → ℝ) : Prop :=
  ContDiff ℝ ω f ∧ ∃ B : Triple → ℝ, ContDiff ℝ ω B ∧ ∀ q t s,
    f (q,t) - f (q,s) = (t-s) * B (q,t,s)

private theorem fixed {f : Parameters → ℝ} (h : ContDiff ℝ ω f) :
    DiffQuot (fun z => f z.1) :=
  ⟨h.comp contDiff_fst,fun _ => 0,contDiff_const,by intros; simp⟩

private theorem variableQuot : DiffQuot (fun z => z.2) :=
  ⟨contDiff_snd,fun _ => 1,contDiff_const,by intros; simp⟩

private theorem plus {f g : Parameters × ℝ → ℝ} (hf : DiffQuot f) (hg : DiffQuot g) :
    DiffQuot (fun z => f z + g z) := by
  obtain ⟨cf,B,cB,b⟩ := hf
  obtain ⟨cg,C,cC,c⟩ := hg
  refine ⟨cf.add cg,fun z => B z + C z,cB.add cC,?_⟩
  intro q t s
  calc
    _ = (f (q,t)-f (q,s)) + (g (q,t)-g (q,s)) := by ring
    _ = _ := by rw [b,c]; ring

private theorem times {f g : Parameters × ℝ → ℝ} (hf : DiffQuot f) (hg : DiffQuot g) :
    DiffQuot (fun z => f z * g z) := by
  obtain ⟨cf,B,cB,b⟩ := hf
  obtain ⟨cg,C,cC,c⟩ := hg
  let t (z : Triple) := (z.1,z.2.1)
  let s (z : Triple) := (z.1,z.2.2)
  have ct : ContDiff ℝ ω t := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have cs : ContDiff ℝ ω s := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  refine ⟨cf.mul cg,fun z => B z * g (t z) + f (s z) * C z,
    (cB.mul (cg.comp ct)).add ((cf.comp cs).mul cC),?_⟩
  intro q v w
  calc
    _ = (f (q,v)-f (q,w)) * g (q,v) + f (q,w) * (g (q,v)-g (q,w)) := by ring
    _ = _ := by rw [b,c]; dsimp [t,s]; ring

private theorem sum {S : Type*} (t : Finset S) (f : S → Parameters × ℝ → ℝ)
    (h : ∀ l, DiffQuot (f l)) : DiffQuot (fun z => ∑ l ∈ t, f l z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (fixed (f := fun _ => (0:ℝ)) contDiff_const)
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using plus (h a) ih

private theorem product {S : Type*} (t : Finset S) (f : S → Parameters × ℝ → ℝ)
    (h : ∀ l, DiffQuot (f l)) : DiffQuot (fun z => ∏ l ∈ t, f l z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (fixed (f := fun _ => (1:ℝ)) contDiff_const)
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using times (h a) ih

private theorem entry (j u v : I) : DiffQuot (fun z : Parameters × ℝ =>
    pencil z.1.1 (Function.update z.1.2 j z.2) u v) := by
  apply sum
  intro l
  apply times
  · exact fixed (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
      (contDiff_fst : ContDiff ℝ ω (Prod.fst : Parameters → Coeff)) u) v) l)
  · by_cases e : l = j
    · subst l; simpa only [Function.update_self] using variableQuot
    · simp only [Function.update_of_ne e]
      exact fixed (contDiff_pi.mp (contDiff_snd : ContDiff ℝ ω (Prod.snd : Parameters → X)) l)

private theorem divided (j : I) : DiffQuot (branchPolynomial j) := by
  unfold branchPolynomial polynomial
  simp_rw [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply sum
  intro σ
  exact times (fixed contDiff_const) (product Finset.univ _ fun i => entry j (σ i) i)

private theorem diagonal {H : Parameters × ℝ → ℝ} (hH : ContDiff ℝ ω H) {B : Triple → ℝ}
    (hB : ContDiff ℝ ω B) (factor : ∀ q t s, H (q,t)-H (q,s) = (t-s)*B (q,t,s))
    (q : Parameters) (s : ℝ) :
    B (q,s,s) = fderiv ℝ H (q,s) (0,1) := by
  have dh : HasDerivAt (fun t : ℝ => H (q,t)-H (q,s)) (fderiv ℝ H (q,s) (0,1)) s :=
    (((hH.differentiable (by simp) (q,s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s q).prodMk (hasDerivAt_id' s))).sub_const _)
  have db : DifferentiableAt ℝ (fun t : ℝ => B (q,t,s)) s :=
    (hB.differentiable (by simp) _).comp s ((differentiableAt_const q).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const s)))
  have other := ((hasDerivAt_id' s).sub_const s).mul db.hasDerivAt
  have eqn : (fun t : ℝ => H (q,t)-H (q,s)) = fun t => (t-s)*B (q,t,s) := funext (fun t => factor q t s)
  rw [eqn] at dh
  simpa using other.unique dh

/-- On a product neighborhood the determinant is exactly an analytic unit
times the difference between one frequency coordinate and the analytic root.
The unit has a single positive lower bound on the whole neighborhood. -/
theorem factorized_sheet (a : Coeff) (ξ : X) (char : polynomial (a,ξ) = 0)
    (reg : gradient (a,ξ) ≠ 0) :
    ∃ (j : I) (root : Parameters → ℝ) (e : Parameters × ℝ → ℝ)
      (U : Set Parameters) (J : Set ℝ) (δ : ℝ),
      IsOpen U ∧ (a,ξ) ∈ U ∧ IsOpen J ∧ ξ j ∈ J ∧ 0 < δ ∧
      ContDiffOn ℝ ω root U ∧ ContDiffOn ℝ ω e (U ×ˢ J) ∧ root (a,ξ) = ξ j ∧
      ∀ q ∈ U, root q ∈ J ∧ ∀ t ∈ J, δ < |e (q,t)| ∧
        polynomial (q.1,Function.update q.2 j t) = (t - root q) * e (q,t) := by
  obtain ⟨j,r,V,J₀,simple,vO,pv,jO,pj,rs,center,zeros⟩ := characteristic_sheet a ξ char reg
  obtain ⟨hp,B,hB,fact⟩ := divided j
  let p : Parameters := (a,ξ)
  let e (z : Parameters × ℝ) := B (z.1,z.2,r z.1)
  have eSmooth : ContDiffOn ℝ ω e (V ×ˢ (univ : Set ℝ)) :=
    hB.contDiffOn.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk
      (rs.comp contDiffOn_fst fun _ hz => hz.1))) (fun _ _ => mem_univ _)
  have atE : ContinuousAt e (p,ξ j) :=
    (eSmooth.contDiffAt ((vO.prod isOpen_univ).mem_nhds ⟨pv,mem_univ _⟩)).continuousAt
  have nz : e (p,ξ j) ≠ 0 := by
    change B (p,ξ j,r (a,ξ)) ≠ 0
    rw [center,diagonal hp hB fact,branch_derivative]; exact simple
  let δ := |e (p,ξ j)|/2
  have positive := abs_pos.mpr nz
  have bound : {z | δ < |e z|} ∈ 𝓝 (p,ξ j) :=
    atE.abs.tendsto (Ioi_mem_nhds (half_lt_self positive))
  obtain ⟨V₁,J₁,v₁,p₁,j₁,t₁,rectangle⟩ := mem_nhds_prod_iff'.mp bound
  let J := J₀ ∩ J₁
  have jo : IsOpen J := jO.inter j₁
  have tj : ξ j ∈ J := ⟨pj,t₁⟩
  have rNear : r ⁻¹' J ∈ 𝓝 p := (rs.contDiffAt (vO.mem_nhds pv)).continuousAt.tendsto (jo.mem_nhds (center ▸ tj))
  obtain ⟨U,hU,uO,pu⟩ := mem_nhds_iff.mp (inter_mem ((vO.inter v₁).mem_nhds ⟨pv,p₁⟩) rNear)
  have sub : U ⊆ V := fun _ hx => (hU hx).1.1
  refine ⟨j,r,e,U,J,δ,uO,pu,jo,tj,half_pos positive,rs.mono sub,
    eSmooth.mono (fun z hz => ⟨sub hz.1,mem_univ _⟩),center,?_⟩
  intro q hq
  refine ⟨(hU hq).2,?_⟩
  intro t ht
  have z := zeros q (sub hq)
  have zr := (z.2 (r q) z.1).mpr rfl
  have fq := fact q t (r q)
  change branchPolynomial j (q,r q) = 0 at zr
  rw [zr,sub_zero] at fq
  exact ⟨@rectangle (q,t) ⟨(hU hq).1.2,ht.2⟩,fq⟩

/-- A fixed spatial ball and a single smooth root for all nearby backgrounds.
Here η supplies the three free frequency coordinates and t supplies the remaining one.
In particular the unit is quantitatively separated from zero on the entire patch. -/
theorem geometric_sheet {O F a} (ref : ReferenceFourOriginal.Reference O F a) {ξ : X}
    (hn : ξ ≠ 0) (char : polynomial (FourDimReconstruction.principalCoefficient (ReferenceOperator.inChart F) 0,ξ) = 0) :
    ∃ (j : I) (root : Parameters → ℝ) (e : Parameters × ℝ → ℝ) (V : Set Coeff) (U : Set X)
      (J : Set ℝ) (r ε δ : ℝ),
      IsOpen V ∧ IsOpen U ∧ ξ ∈ U ∧ IsOpen J ∧ ξ j ∈ J ∧ 0 < r ∧ 0 < ε ∧ 0 < δ ∧
      Metric.ball (0:FourDimReconstruction.E) r ⊆ ReferenceOperator.splitChart ⁻¹' O ∧
      ContDiffOn ℝ ω root (V ×ˢ U) ∧ ContDiffOn ℝ ω e ((V ×ˢ U) ×ˢ J) ∧
      ∀ (G : FourDimReconstruction.E → FourDimReconstruction.W) (x : FourDimReconstruction.E),
        x ∈ Metric.ball (0:FourDimReconstruction.E) r →
        dist (ReferenceNeighborhood.jet G x) (ReferenceNeighborhood.jet (ReferenceOperator.inChart F) x) < ε →
        ∀ η ∈ U,
          let q : Parameters := (FourDimReconstruction.principalCoefficient G x, η)
          q.1 ∈ V ∧ root q ∈ J ∧ ∀ t ∈ J, δ < |e (q,t)| ∧
            polynomial (q.1,Function.update η j t) = (t - root q) * e (q,t) := by
  let b := FourDimReconstruction.principalCoefficient (ReferenceOperator.inChart F) 0
  obtain ⟨d,hd,detEq⟩ := ReferenceOperator.reference_determinant ref
  have reg : gradient (b,ξ) ≠ 0 := regular_of_equivalent_determinant b
    (frequencyEquiv FourDimSeed.frame FourDimSeed.frame_det_ne).symm hd detEq hn
  obtain ⟨j,root,e,P,J,δ,po,pP,jo,tj,hδ,rs,es,_,fac⟩ := factorized_sheet b ξ char reg
  obtain ⟨V,U,vo,bV,uo,ξU,sub⟩ := mem_nhds_prod_iff'.mp (po.mem_nhds pP)
  obtain ⟨r,ε,hr,he,dom,near⟩ := ReferenceNeighborhood.coefficients_on_fixed_ball ref (vo.mem_nhds bV)
  refine ⟨j,root,e,V,U,J,r,ε,δ,vo,uo,ξU,jo,tj,hr,he,hδ,dom,rs.mono sub,
    es.mono (fun z hz => ⟨sub hz.1,hz.2⟩),?_⟩
  intro G x hx close η hη
  have bval := near G x hx close
  exact ⟨bval,fac _ (@sub (FourDimReconstruction.principalCoefficient G x,η) ⟨bval,hη⟩)⟩

end
end Conformal49.CharacteristicFactor
