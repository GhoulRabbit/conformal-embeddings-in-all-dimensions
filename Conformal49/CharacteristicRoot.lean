import Conformal49.CharacteristicCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A characteristic sheet as an analytic graph in the coefficient and frequency variables. -/
namespace Conformal49.CharacteristicRoot
open Matrix Set Filter Schlafli Schlafli.FourSymbolStability
open CharacteristicCharts CharacteristicReduction
open scoped Topology ContDiff

noncomputable section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

omit [CompleteSpace D] in
private theorem triangle (L : (D × ℝ) →L[ℝ] ℝ) (h : L (0,1) ≠ 0) :
    ∃ e : (D × ℝ) ≃L[ℝ] D × ℝ,
      e.toContinuousLinearMap = (ContinuousLinearMap.fst ℝ D ℝ).prod L := by
  let u := Units.mk0 (L (0,1)) h
  refine ⟨(ContinuousLinearEquiv.refl ℝ D).skewProd
    (ContinuousLinearEquiv.unitsEquivAut ℝ u) (L.comp (ContinuousLinearMap.inl ℝ D ℝ)),?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · change v.2 * L (0,1) + L (v.1,0) = L v
    have hv : v = v.2 • ((0,1) : D × ℝ) + (v.1,0) := by ext <;> simp
    conv_rhs => rw [hv,map_add,map_smul]
    rfl

/-- The same open interval isolates the simple root for every parameter in one open set. -/
private theorem graph {H : D × ℝ → ℝ} (sm : ContDiff ℝ ω H) (p : D) (t : ℝ)
    (zero : H (p,t) = 0) (simple : fderiv ℝ H (p,t) (0,1) ≠ 0) :
    ∃ (root : D → ℝ) (U : Set D) (J : Set ℝ), IsOpen U ∧ p ∈ U ∧ IsOpen J ∧ t ∈ J ∧
      ContDiffOn ℝ ω root U ∧ root p = t ∧
      ∀ q ∈ U, root q ∈ J ∧ ∀ s ∈ J, H (q,s) = 0 ↔ s = root q := by
  let F (z : D × ℝ) := (z.1,H z)
  have hs : ContDiffAt ℝ ω F (p,t) := contDiffAt_fst.prodMk sm.contDiffAt
  obtain ⟨e,eqe⟩ := triangle _ simple
  have df : HasFDerivAt F e.toContinuousLinearMap (p,t) := by
    rw [eqe]
    exact hasFDerivAt_fst.prodMk ((sm.differentiable (by simp)) _).hasFDerivAt
  have order : (1 : WithTop ℕ∞) ≤ ω := le_top
  let c := hs.toPartialHomeomorph F df order
  let y (q : D) := (q,(0:ℝ))
  have image : F (p,t) = y p := Prod.ext rfl zero
  have cp : (p,t) ∈ c.source := hs.mem_toPartialHomeomorph_source df order
  have cy : y p ∈ c.target := image ▸ hs.image_mem_toPartialHomeomorph_target df order
  have ci : c.symm (y p) = (p,t) := by rw [← image]; exact c.left_inv cp
  have cs : ContDiffAt ℝ ω (fun w => c.symm w) (y p) := by
    rw [← image]; exact hs.to_localInverse df order
  let root (q : D) := (c.symm (y q)).2
  have hy : ContDiff ℝ ω y := contDiff_id.prodMk contDiff_const
  have rs : ContDiffAt ℝ ω root p := contDiffAt_snd.comp p (cs.comp p hy.contDiffAt)
  have rp : root p = t := congrArg Prod.snd ci
  obtain ⟨V,J,Vo,pV,Jo,tJ,box⟩ := mem_nhds_prod_iff'.mp (c.open_source.mem_nhds cp)
  have rootJ : ∀ᶠ q in 𝓝 p, root q ∈ J :=
    rs.continuousAt.tendsto (Jo.mem_nhds (rp ▸ tJ))
  have inTarget : ∀ᶠ q in 𝓝 p, y q ∈ c.target := hy.continuous.continuousAt.tendsto (c.open_target.mem_nhds cy)
  have inV : ∀ᶠ q in 𝓝 p, q ∈ V := Vo.mem_nhds pV
  have good := (inV.and inTarget).and (rootJ.and (rs.eventually (by simp)))
  obtain ⟨U,sub,Uo,pU⟩ := mem_nhds_iff.mp good
  refine ⟨root,U,J,Uo,pU,Jo,tJ,fun q hq => (sub hq).2.2.contDiffWithinAt,rp,?_⟩
  intro q hq
  obtain ⟨⟨qV,qT⟩,qr,_⟩ := sub hq
  have rr : F (c.symm (y q)) = y q := c.right_inv qT
  have first := congrArg Prod.fst rr
  have back : c.symm (y q) = (q,root q) := Prod.ext first rfl
  have value : H (q,root q) = 0 := by rw [back] at rr; exact congrArg Prod.snd rr
  refine ⟨qr,?_⟩
  intro s sJ
  constructor
  · intro z
    have src : (q,s) ∈ c.source := box ⟨qV,sJ⟩
    have hit : F (q,s) = y q := Prod.ext rfl z
    have inv : c.symm (y q) = (q,s) := by rw [← hit]; exact c.left_inv src
    exact (congrArg Prod.snd inv).symm
  · rintro rfl; exact value

abbrev Parameters := Coeff × X

/-- Replace one frequency component; the other three retain their values. -/
def branchPolynomial (j : I) (z : Parameters × ℝ) :=
  polynomial (z.1.1,Function.update z.1.2 j z.2)

theorem branch_smooth (j : I) : ContDiff ℝ ω (branchPolynomial j) := by
  let freq (z : Parameters × ℝ) := Function.update z.1.2 j z.2
  have hf : ContDiff ℝ ω freq := by
    apply contDiff_pi.mpr
    intro k
    by_cases eq : k = j
    · subst k; simpa [freq] using (contDiff_snd : ContDiff ℝ ω (Prod.snd : Parameters × ℝ → ℝ))
    · simp only [freq,Function.update_of_ne eq]
      exact contDiff_pi.mp (contDiff_snd.comp contDiff_fst : ContDiff ℝ ω (fun z : Parameters × ℝ => z.1.2)) k
  apply contDiffOn_univ.mp
  apply PivotRegularity.determinant_on
  exact pencil_entries (contDiff_fst.comp contDiff_fst).contDiffOn hf.contDiffOn

theorem branch_derivative (a : Coeff) (ξ : X) (j : I) :
    fderiv ℝ (branchPolynomial j) ((a,ξ),ξ j) (0,1) = gradient (a,ξ) j := by
  let p : Parameters := (a,ξ)
  have lp : HasDerivAt (fun t : ℝ => (p,t)) (0,1) (ξ j) :=
    (hasDerivAt_const (ξ j) p).prodMk (hasDerivAt_id' _)
  have chain := ((branch_smooth j).differentiable (by simp) (p,ξ j)).hasFDerivAt.comp_hasDerivAt (ξ j) lp
  have line : HasDerivAt (fun t : ℝ => Function.update ξ j t) (unitVector j) (ξ j) := by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases eq : k = j
    · subst k; simpa [unitVector] using hasDerivAt_id' (ξ j)
    · simpa [unitVector,Function.update_of_ne eq,eq] using hasDerivAt_const (ξ j) (ξ k)
  have un : Function.update ξ j (ξ j) = ξ := Function.update_eq_self _ _
  have rhs := (polynomial_smooth.differentiable le_rfl (a,ξ)).hasFDerivAt.comp_hasDerivAt_of_eq (ξ j)
    ((hasDerivAt_const (ξ j) a).prodMk line) (by rw [un])
  exact chain.unique rhs

/-- Every regular characteristic covector lies on a single analytic sheet in
a product neighborhood. The coefficient is a parameter, so the same graph
also describes the symbols of nearby smooth geometric backgrounds. -/
theorem characteristic_sheet (a : Coeff) (ξ : X) (char : polynomial (a,ξ) = 0)
    (reg : gradient (a,ξ) ≠ 0) :
    ∃ (j : I) (root : Parameters → ℝ) (U : Set Parameters) (J : Set ℝ),
      gradient (a,ξ) j ≠ 0 ∧ IsOpen U ∧ (a,ξ) ∈ U ∧ IsOpen J ∧ ξ j ∈ J ∧ ContDiffOn ℝ ω root U ∧ root (a,ξ) = ξ j ∧
      ∀ q ∈ U, root q ∈ J ∧ ∀ s ∈ J, polynomial (q.1,Function.update q.2 j s) = 0 ↔ s = root q := by
  have nz : ∃ j, gradient (a,ξ) j ≠ 0 := by
    by_contra! hz; exact reg (funext hz)
  obtain ⟨j,hj⟩ := nz
  have zero : branchPolynomial j ((a,ξ),ξ j) = 0 := by simpa [branchPolynomial] using char
  have simple : fderiv ℝ (branchPolynomial j) ((a,ξ),ξ j) (0,1) ≠ 0 := by rwa [branch_derivative]
  obtain ⟨r,U,J,conditions⟩ := graph (branch_smooth j) (a,ξ) (ξ j) zero simple
  exact ⟨j,r,U,J,hj,conditions⟩

end
end Conformal49.CharacteristicRoot
