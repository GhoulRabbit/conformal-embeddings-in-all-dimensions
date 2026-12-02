import Conformal49.TorusFourier
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivatives of a smooth periodic lift descend to continuous fields on the
four-torus. This supplies the integration-by-parts data for an actual function. -/
namespace Conformal49.PeriodicJets
open Set Filter TorusFourier
open scoped Topology ContDiff
noncomputable section

theorem quotient : IsOpenQuotientMap descend :=
  IsOpenQuotientMap.piMap (fun _ : Fin 4 =>
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle)))

theorem descend_add (x y : X) : descend (x+y) = descend x + descend y := rfl

private def axis (i : Fin 4) : X := Pi.single i 1

private theorem descend_line (i : Fin 4) (t : ℝ) (x : X) :
    descend (t • axis i + x) = shift i t + descend x := by
  rw [descend_add]
  congr 1
  ext j
  by_cases h : j = i
  · subst j; simp [descend,axis,shift]
  · simp [descend,axis,shift,Pi.single_eq_of_ne h]

private def D (f : Field) (i : Fin 4) (m : ℕ) (x : X) : ℂ :=
  iteratedFDeriv ℝ m (f ∘ descend) x (fun _ => axis i)

private theorem compatible (f : Field) (i : Fin 4) (m : ℕ) {x y : X}
    (h : descend x = descend y) : D f i m x = D f i m y := by
  have hfun : (fun z : X => (f ∘ descend) (x+z)) = (fun z => (f ∘ descend) (y+z)) := by
    funext z
    simp only [Function.comp_apply,descend_add,h]
  have e := congrArg (fun g : X → ℂ => iteratedFDeriv ℝ m g 0 (fun _ => axis i)) hfun
  simpa only [iteratedFDeriv_comp_add_left,add_zero,D] using e

private def liftPoint := Function.surjInv quotient.surjective
private theorem lift_ok (z : Torus) : descend (liftPoint z) = z :=
  Function.rightInverse_surjInv quotient.surjective z

private theorem Dlift (f : Field) (i : Fin 4) (m : ℕ) (x : X) :
    D f i m (liftPoint (descend x)) = D f i m x :=
  compatible f i m (lift_ok _)

private def jetField (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) (i : Fin 4) (m : ℕ) : Field :=
  ⟨fun z => D f i m (liftPoint z), by
    apply quotient.continuous_comp_iff.mp
    change Continuous (fun x => D f i m (liftPoint (descend x)))
    simp_rw [Dlift]
    have hd := hf.differentiable_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m))
    exact Differentiable.continuous (𝕜 := ℝ) (f := D f i m) (fun x =>
      ((hd x).hasFDerivAt.continuousMultilinear_apply_const (fun _ => axis i)).differentiableAt)⟩

private theorem eval_jet (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) (i : Fin 4) (m : ℕ) (x : X) :
    jetField f hf i m (descend x) = D f i m x := Dlift f i m x

private theorem tower_laws (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) :
    (∀ i, jetField f hf i 0 = f) ∧ ∀ i m, AxisDeriv (jetField f hf i m) (jetField f hf i (m+1)) i := by
  constructor
  · intro i
    ext z
    obtain ⟨x,rfl⟩ := quotient.surjective z
    rw [eval_jet]
    simp [D]
  · intro i m z t
    obtain ⟨x,rfl⟩ := quotient.surjective z
    simp_rw [← descend_line,eval_jet]
    have hd := hf.differentiable_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m))
    have line : HasDerivAt (fun r : ℝ => r • axis i + x) (axis i) t := by
      simpa using ((hasDerivAt_id t).smul_const (axis i)).add_const x
    have ev := ((hd (t • axis i+x)).hasFDerivAt.continuousMultilinear_apply_const (fun _ => axis i)).comp_hasDerivAt t line
    simpa only [D,iteratedFDeriv_succ_apply_left,Function.comp_apply,ContinuousLinearMap.flipMultilinear_apply_apply] using ev

/-- A coordinate derivative descends continuously as soon as that order
exists continuously on the periodic lift. -/
private def finiteJet (f : Field) {n : ℕ} (hf : ContDiff ℝ n (f ∘ descend))
    (i : Fin 4) (j : ℕ) (hj : j ≤ n) : Field :=
  ⟨fun z => D f i j (liftPoint z), by
    apply quotient.continuous_comp_iff.mp
    change Continuous (fun x => D f i j (liftPoint (descend x)))
    simp_rw [Dlift]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => X) ℂ (fun _ => axis i)).continuous.comp
      (hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj))⟩

private theorem finiteJet_axis (f : Field) {n : ℕ} (hf : ContDiff ℝ n (f ∘ descend))
    (i : Fin 4) (j : ℕ) (hj : j < n) :
    AxisDeriv (finiteJet f hf i j hj.le) (finiteJet f hf i (j+1) hj) i := by
  intro z t
  obtain ⟨x,rfl⟩ := quotient.surjective z
  have ev (m : ℕ) (hm : m ≤ n) (x : X) :
      finiteJet f hf i m hm (descend x) = D f i m x := Dlift f i m x
  simp_rw [← descend_line,ev]
  have hd := hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  have line : HasDerivAt (fun r : ℝ => r • axis i + x) (axis i) t := by
    simpa using ((hasDerivAt_id t).smul_const (axis i)).add_const x
  have d := ((hd (t • axis i+x)).hasFDerivAt.continuousMultilinear_apply_const (fun _ => axis i)).comp_hasDerivAt t line
  simpa only [D,iteratedFDeriv_succ_apply_left,Function.comp_apply,ContinuousLinearMap.flipMultilinear_apply_apply] using d

/-- Integration by parts exactly n times. No derivative above n enters the
statement or the proof, including the continuity of the top derivative. -/
theorem finite_axis_coefficient (f : Field) {n : ℕ} (hf : ContDiff ℝ n (f ∘ descend))
    (i : Fin 4) (k : Mode) {B : ℝ} (hB : 0 ≤ B)
    (cap : ∀ x, ‖iteratedFDeriv ℝ n (f ∘ descend) x‖ ≤ B) :
    ‖freq i k‖^n * ‖coeff f k‖ ≤ B := by
  have recurrence (j : ℕ) (hj : j ≤ n) :
      coeff (finiteJet f hf i j hj) k = (freq i k)^j * coeff f k := by
    induction j with
    | zero =>
      have e : finiteJet f hf i 0 hj = f := by
        ext z
        obtain ⟨x,rfl⟩ := quotient.surjective z
        change D f i 0 (liftPoint (descend x)) = _
        rw [Dlift]
        simp [D]
      simp [e]
    | succ j ih =>
      rw [coeff_derivative (finiteJet_axis f hf i j hj),ih (Nat.le_of_succ_le hj),pow_succ]
      ring
  have fieldcap : ‖finiteJet f hf i n le_rfl‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hB).mpr
    intro z
    obtain ⟨x,rfl⟩ := quotient.surjective z
    change ‖D f i n (liftPoint (descend x))‖ ≤ B
    rw [Dlift]
    apply ((iteratedFDeriv ℝ n (f ∘ descend) x).le_opNorm (fun _ => axis i)).trans
    simpa [axis,Pi.norm_single] using cap x
  have eqn := congrArg norm (recurrence n le_rfl)
  rw [norm_mul,norm_pow] at eqn
  exact eqn.symm.trans_le ((coeff_sup _ _).trans fieldcap)

theorem controlled_tower (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) :
    ∃ v : Fin 4 → ℕ → Field, (∀ i, v i 0 = f) ∧ (∀ i m, AxisDeriv (v i m) (v i (m+1)) i) ∧
      ∀ i m (B : ℝ), 0 ≤ B → (∀ x : X, ‖iteratedFDeriv ℝ m (f ∘ descend) x‖ ≤ B) → ‖v i m‖ ≤ B := by
  refine ⟨jetField f hf,(tower_laws f hf).1,(tower_laws f hf).2,?_⟩
  intro i m B hB bound
  apply (ContinuousMap.norm_le _ hB).mpr
  intro z
  obtain ⟨x,rfl⟩ := quotient.surjective z
  rw [eval_jet]
  apply ((iteratedFDeriv ℝ m (f ∘ descend) x).le_opNorm (fun _ => axis i)).trans
  simpa [axis,Pi.norm_single] using bound x

theorem derivative_tower (f : Field) (hf : ContDiff ℝ ∞ (f ∘ descend)) :
    ∃ v : Fin 4 → ℕ → Field, (∀ i, v i 0 = f) ∧ ∀ i m, AxisDeriv (v i m) (v i (m+1)) i :=
  ⟨jetField f hf,tower_laws f hf⟩

end
end Conformal49.PeriodicJets
