import Conformal49.ScalarizedEvolution

/-! Applying the differential cofactor and taking real parts gives an actual
field for the original, unmultiplied four-equation operator. -/
namespace Conformal49.CofactorAction
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily OscillatoryWords OscillatoryExpansion GeometricCofactor OperatorEntries
open scoped Topology ContDiff
noncomputable section

theorem smooth_word {U : Set TimePhase} (uo : IsOpen U) (w : List Op) (hw : ∀ p ∈ w, Op.SmoothOn p U)
    {f : TimePhase → ℂ} (hf : ContDiffOn ℝ ord f U) :
    ContDiffOn ℝ ord (OscillatoryExpansion.word w f) U := by
  induction w with
  | nil => exact hf
  | cons p w ih =>
    have reg := hw p (List.mem_cons_self ..)
    have sw := ih (fun q h => hw q (List.mem_cons_of_mem _ h))
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn reg.2).mul sw).add
      ((sw.fderiv_of_isOpen uo (m := ord) (by simp [ord])).clm_apply (spatial.contDiff.comp_contDiffOn reg.1))

def lifted (G : E → W) (u : Fin 4 → TimePhase → ℂ) (j : Fin 4) (z : TimePhase) : ℂ :=
  ∑ ν, ∑ σ, (weight j ν σ : ℂ) * OscillatoryExpansion.word (minor G j ν σ) (u ν) z

private theorem regular_minor {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {u : Fin 4 → TimePhase → ℂ} (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    (j ν : Fin 4) (σ : Perm3) : ContDiffOn ℝ ord (OscillatoryExpansion.word (minor G j ν σ) (u ν)) U :=
  smooth_word uo _ (fun p h => term_smooth op hg piv inside 0 j ν σ p (List.mem_cons_of_mem _ h)) (hu ν)

theorem smooth_lifted {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {u : Fin 4 → TimePhase → ℂ} (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    (j : Fin 4) : ContDiffOn ℝ ord (lifted G u j) U := by
  unfold lifted
  apply ContDiffOn.sum; intro ν _
  apply ContDiffOn.sum; intro σ _
  exact contDiffOn_const.mul (regular_minor op hg piv uo inside hu j ν σ)

private theorem on_sum {α : Type*} (s : Finset α) (p : Op) {f : α → TimePhase → ℂ} {z : TimePhase}
    (reg : ∀ k ∈ s, DifferentiableAt ℝ (f k) z) :
    operate p (fun y => ∑ k ∈ s, f k y) z = ∑ k ∈ s, operate p (f k) z := by
  simp only [operate,fderiv_sum reg,ContinuousLinearMap.sum_apply,Finset.mul_sum,Finset.sum_add_distrib]

private theorem on_scale (p : Op) (c : ℂ) {f : TimePhase → ℂ} {z : TimePhase}
    (reg : DifferentiableAt ℝ f z) : operate p (fun y => c * f y) z = c * operate p f z := by
  simp only [operate,(reg.hasFDerivAt.const_mul c).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem on_real (p : Op) {f : TimePhase → ℂ} {z : TimePhase}
    (reg : DifferentiableAt ℝ f z) : p.apply (fun y => (f y).re) z = (operate p f z).re := by
  have d := (Complex.reCLM.hasFDerivAt.comp z reg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (f y).re) z = _ at d
  simp [Op.apply,operate,d,ContinuousLinearMap.comp_apply]

theorem composition {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) (u : Fin 4 → TimePhase → ℂ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    {z : TimePhase} (hz : z ∈ U) (i : Fin 4) :
    ∑ j, operate (entry G i j) (lifted G u j) z = ScalarizedEvolution.operator G u z i := by
  have sw (j ν : Fin 4) (σ : Perm3) := ((regular_minor op hg piv uo inside hu j ν σ).contDiffAt
    (uo.mem_nhds hz)).differentiableAt (by simp [ord])
  have dist (j : Fin 4) : operate (entry G i j) (lifted G u j) z =
      ∑ ν, ∑ σ, (weight j ν σ : ℂ) * OscillatoryExpansion.word (term G i j ν σ) (u ν) z := by
    unfold lifted
    rw [on_sum Finset.univ _ (fun ν _ => DifferentiableAt.sum (fun σ _ => (sw j ν σ).const_mul _))]
    apply Finset.sum_congr rfl
    intro ν _
    rw [on_sum Finset.univ _ (fun σ _ => (sw j ν σ).const_mul _)]
    apply Finset.sum_congr rfl
    intro σ _
    exact on_scale _ _ (sw j ν σ)
  simp_rw [dist]
  exact Finset.sum_comm

theorem realization_scaled {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) (u : Fin 4 → TimePhase → ℂ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    {z : TimePhase} (hz : z ∈ U) (i : Fin 4) (c : ℂ) :
    reducedOperator G (fun j x => (c * lifted G u j (slice z x)).re) z.2.1 i =
      (c * ScalarizedEvolution.operator G u z i).re := by
  have sm (j : Fin 4) := ((smooth_lifted op hg piv uo inside hu j).contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])
  have re := actual G (fun j q => (c * lifted G u j q).re) z
    (fun j => Complex.reCLM.differentiableAt.comp z ((sm j).const_mul c)) i
  change reducedOperator G (fun j x => (c * lifted G u j (slice z x)).re) z.2.1 i = _ at re
  rw [re,← composition op hg piv uo inside u hu hz i,Finset.mul_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (on_real _ ((sm j).const_mul c)).trans
    (congrArg Complex.re (on_scale _ c (sm j)))

theorem realization {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) (u : Fin 4 → TimePhase → ℂ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    {z : TimePhase} (hz : z ∈ U) (i : Fin 4) :
    reducedOperator G (fun j x => (lifted G u j (slice z x)).re) z.2.1 i =
      (ScalarizedEvolution.operator G u z i).re := by
  simpa only [one_mul] using realization_scaled op hg piv uo inside u hu hz i 1

end
end Conformal49.CofactorAction
