import Conformal49.PathFlow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

/-! Smooth dependence of a fixed point on parameters throughout a prescribed
open set. The parameter space and the unknown can both be Banach spaces. -/
namespace Conformal49.SmoothContraction
open Set Filter
open scoped Topology ContDiff NNReal
noncomputable section

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def residual (A : P × Y → Y) (z : P × Y) : P × Y := (z.1,z.2 - A z)

/-- On a contracting fibre, the derivative in the unknown is invertible.
The parameter derivative may have any size. -/
theorem residual_equiv {A : P × Y → Y} {p : P} {y : Y}
    (hs : ContDiffAt ℝ ∞ A (p,y)) {k : ℝ≥0} (hk : ContractingWith k (fun v => A (p,v))) :
    ∃ e : (P × Y) ≃L[ℝ] P × Y, HasFDerivAt (residual A) e.toContinuousLinearMap (p,y) := by
  let D := fderiv ℝ A (p,y)
  let J := D.comp (ContinuousLinearMap.inr ℝ P Y)
  let Q := D.comp (ContinuousLinearMap.inl ℝ P Y)
  have da : HasFDerivAt A D (p,y) := (hs.differentiableAt (by simp)).hasFDerivAt
  have line : HasFDerivAt (fun v : Y => (p,v)) (ContinuousLinearMap.inr ℝ P Y) y :=
    (hasFDerivAt_const p y).prodMk (hasFDerivAt_id y)
  have partialD : HasFDerivAt (fun v => A (p,v)) J y := da.comp y line
  have bound : ‖J‖ < 1 := by
    rw [← partialD.fderiv]
    exact (norm_fderiv_le_of_lipschitz ℝ hk.2).trans_lt (by exact_mod_cast hk.1)
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one bound
  let B := ContinuousLinearEquiv.unitsEquiv ℝ Y u
  have Bval : B.toContinuousLinearMap = 1 - J := hu
  let e := (ContinuousLinearEquiv.refl ℝ P).skewProd B (-Q)
  have dr := hasFDerivAt_fst (𝕜 := ℝ) (p := (p,y)) |>.prodMk (hasFDerivAt_snd.sub da)
  refine ⟨e,?_⟩
  convert dr using 1
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · change B.toContinuousLinearMap v.2 + (-Q) v.1 = v.2 - D v
    rw [Bval]
    change (v.2 - D (0,v.2)) + -(D (v.1,0)) = v.2 - D v
    have split : D v = D (v.1,0) + D (0,v.2) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    rw [split]
    abel

variable [CompleteSpace P]

/-- Fibrewise fixed points glue smoothly on the *given* open parameter set,
with no shrinkage depending on their higher derivatives. -/
theorem smooth_on {A : P × Y → Y} {U : Set P} (op : IsOpen U)
    (hs : ContDiffOn ℝ ∞ A (U ×ˢ univ)) {k : ℝ≥0}
    (hk : ∀ p ∈ U, ContractingWith k (fun v => A (p,v))) {u : P → Y}
    (fix : ∀ p ∈ U, A (p,u p) = u p) : ContDiffOn ℝ ∞ u U := by
  intro p hp
  let z := (p,u p)
  let F := residual A
  have ms : z ∈ U ×ˢ (univ : Set Y) := ⟨hp,mem_univ _⟩
  have ha := hs.contDiffAt ((op.prod isOpen_univ).mem_nhds ms)
  have hF : ContDiffAt ℝ ∞ F z := contDiffAt_fst.prodMk (contDiffAt_snd.sub ha)
  obtain ⟨e,de⟩ := residual_equiv ha (hk p hp)
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let c := hF.toPartialHomeomorph F de h1
  let b (q : P) : P × Y := (q,0)
  have bs : ContDiff ℝ ∞ b := contDiff_id.prodMk contDiff_const
  have val : F z = b p := by simp [z,F,residual,b,fix p hp]
  have target : b p ∈ c.target := val ▸ hF.image_mem_toPartialHomeomorph_target de h1
  have inv : ContDiffAt ℝ ∞ (fun w => c.symm w) (b p) := by
    rw [← val]
    exact hF.to_localInverse de h1
  have candidate : ContDiffAt ℝ ∞ (fun q => (c.symm (b q)).2) p :=
    contDiffAt_snd.comp p (inv.comp p bs.contDiffAt)
  apply (candidate.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [op.mem_nhds hp,bs.continuous.continuousAt.tendsto (c.open_target.mem_nhds target)]
    with q hq htarget
  have eqn : F (c.symm (b q)) = b q := c.right_inv htarget
  have left : (c.symm (b q)).1 = q := congrArg Prod.fst eqn
  have equation := congrArg Prod.snd eqn
  let v := (c.symm (b q)).2
  have pair : c.symm (b q) = (q,v) := Prod.ext left rfl
  change v - A (c.symm (b q)) = 0 at equation
  rw [pair,sub_eq_zero] at equation
  exact (hk q hq).fixedPoint_unique' (fix q hq) equation.symm

theorem exists_smooth {A : P × Y → Y} {U : Set P} (op : IsOpen U)
    (hs : ContDiffOn ℝ ∞ A (U ×ˢ univ)) {k : ℝ≥0}
    (hk : ∀ p ∈ U, ContractingWith k (fun v => A (p,v))) :
    ∃ u : P → Y, ContDiffOn ℝ ∞ u U ∧ ∀ p ∈ U, A (p,u p) = u p := by
  classical
  let u (p : P) : Y := if hp : p ∈ U then (hk p hp).fixedPoint _ else 0
  have fix (p : P) (hp : p ∈ U) : A (p,u p) = u p := by
    simp only [u,dif_pos hp]
    exact (hk p hp).fixedPoint_isFixedPt
  exact ⟨u,smooth_on op hs hk fix,fix⟩

end
end Conformal49.SmoothContraction
