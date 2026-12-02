import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative bounds for inversion in a real Banach algebra, including
infinite-dimensional endomorphism algebras. A translation and two bounded
multiplications reduce every derivative to the single one at the identity. -/
namespace Conformal49.InverseJetBounds
open Set Filter
open scoped Topology ContDiff
noncomputable section

theorem pull_linear {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set Y} (uo : IsOpen U) {f : Y → Z} (sf : ContDiffOn ℝ ∞ f U) (L : X →L[ℝ] Y)
    (n : ℕ) {x : X} (hx : L x ∈ U) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖^n := by
  have bo := uo.preimage L.continuous
  have eqn := L.iteratedFDerivWithin_comp_right sf uo.uniqueDiffOn bo.uniqueDiffOn hx (i := n)
    (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen n bo hx,iteratedFDerivWithin_of_isOpen n uo hx] at eqn
  rw [eqn]
  simpa only [Finset.prod_const,Finset.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

theorem pull_nonexpansive {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set Y} (uo : IsOpen U) {f : Y → Z} (sf : ContDiffOn ℝ ∞ f U) (L : X →L[ℝ] Y)
    (bound : ∀ y, ‖L y‖ ≤ ‖y‖) (n : ℕ) {x : X} (hx : L x ∈ U) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  have ln : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun y => by simpa only [one_mul] using bound y)
  exact (pull_linear uo sf L n hx).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ L.opNorm_nonneg ln))

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem reverse_units {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x*y) = Ring.inverse y * Ring.inverse x := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [← Units.val_mul,Ring.inverse_unit,Ring.inverse_unit,Ring.inverse_unit,mul_inv_rev,Units.val_mul]

theorem at_unit (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : R, IsUnit x →
      ‖iteratedFDeriv ℝ n Ring.inverse x‖ ≤ C * ‖Ring.inverse x‖^(n+1) := by
  let g (z : R) := Ring.inverse (1+z)
  let U : Set R := {z | IsUnit (1+z)}
  have uo : IsOpen U := Units.isOpen.preimage (continuous_const.add continuous_id)
  have sg : ContDiffOn ℝ ∞ g U := by
    intro z hz
    obtain ⟨u,hu⟩ := hz
    have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) u
    rw [hu] at h
    exact (h.comp z (contDiffAt_const.add contDiffAt_id)).contDiffWithinAt
  let C := ‖iteratedFDeriv ℝ n g 0‖
  refine ⟨C,norm_nonneg _,?_⟩
  intro x hx
  let j := Ring.inverse x
  let L : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R j
  let J : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R).flip j
  have ln : ‖L‖ ≤ ‖j‖ := L.opNorm_le_bound (norm_nonneg _) (fun v => norm_mul_le j v)
  have jn : ‖J‖ ≤ ‖j‖ := J.opNorm_le_bound (norm_nonneg _) (fun v => (norm_mul_le v j).trans_eq (mul_comm ..))
  let B := L ⁻¹' U
  have bo : IsOpen B := uo.preimage L.continuous
  have zeroU : (0:R) ∈ U := by change IsUnit (1+0:R); simp
  have base : (0:R) ∈ B := by change L 0 ∈ U; rwa [map_zero]
  have smooth : ContDiffOn ℝ ∞ (g ∘ L) B := sg.comp L.contDiff.contDiffOn (fun _ h => h)
  have same : EqOn (fun h => Ring.inverse (h+x)) (J ∘ (g ∘ L)) B := by
    intro h hB
    have factor : h+x = x * (1+L h) := by
      change h+x = x * (1+j*h)
      rw [mul_add,mul_one,← mul_assoc,Ring.mul_inverse_cancel x hx,one_mul,add_comm]
    change Ring.inverse (h+x) = Ring.inverse (1+L h) * Ring.inverse x
    rw [factor,reverse_units hx (show IsUnit (1+L h) from hB)]
  have at0 := same.iteratedFDerivWithin (𝕜 := ℝ) n base
  rw [iteratedFDerivWithin_of_isOpen n bo base,iteratedFDerivWithin_of_isOpen n bo base,
    iteratedFDeriv_comp_add_right,zero_add] at at0
  have leN : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [at0,J.iteratedFDeriv_comp_left (smooth.contDiffAt (bo.mem_nhds base)) leN]
  have first := J.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n (g ∘ L) 0)
  have bound := pull_linear uo sg L n base
  rw [map_zero] at bound
  apply first.trans
  calc
    _ ≤ ‖j‖ * (C*‖L‖^n) := mul_le_mul jn bound (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖j‖ * (C*‖j‖^n) := by gcongr
    _ = C*‖j‖^(n+1) := by rw [pow_succ]; ring

theorem inverse_one_sub_linear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →L[ℝ] R) (small : ∀ x, ‖D x‖ ≤ ‖x‖) (units : ∀ x, IsUnit (1-D x)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n (fun y => Ring.inverse (1-D y)) x‖ ≤
        C * ‖Ring.inverse (1-D x)‖^(n+1) := by
  let f (h : R) := Ring.inverse (h+1)
  let U : Set R := {h | IsUnit (h+1)}
  have uo : IsOpen U := Units.isOpen.preimage (continuous_id.add continuous_const)
  have sf : ContDiffOn ℝ ∞ f U := by
    intro z hz
    obtain ⟨u,hu⟩ := hz
    have s := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) u
    rw [hu] at s
    exact (s.comp z (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
  let L := -D
  have ln (x : X) : ‖L x‖ ≤ ‖x‖ := by simpa only [L,ContinuousLinearMap.neg_apply,norm_neg] using small x
  have shift (x : X) : L x+1 = 1-D x := by
    change -D x+1 = 1-D x; rw [add_comm,sub_eq_add_neg]
  have eqn : f ∘ L = fun x => Ring.inverse (1-D x) := funext fun x => congrArg Ring.inverse (shift x)
  obtain ⟨C,cn,ij⟩ := at_unit (R := R) n
  refine ⟨C,cn,?_⟩
  intro x
  have mem : L x ∈ U := by change IsUnit (L x+1); rw [shift]; exact units x
  have b := pull_nonexpansive uo sf L ln n mem
  rw [eqn] at b
  have df : iteratedFDeriv ℝ n f (L x) = iteratedFDeriv ℝ n Ring.inverse (1-D x) := by
    dsimp only [f]; rw [iteratedFDeriv_comp_add_right,shift]
  rw [df] at b
  exact b.trans (ij _ (units x))

/-! Give the operator and its resolvent separate names. This lets applications
use the actual integral operator without unfolding it inside a derivative. -/
theorem named_resolvent {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : X → R) (S : X → R) (D : X →L[ℝ] R) (small : ∀ x, ‖D x‖ ≤ ‖x‖)
    (rep : ∀ x, D x = K x) (defS : ∀ x, S x = Ring.inverse (1-K x))
    (unit : ∀ x, IsUnit (1-K x)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n S x‖ ≤ C * ‖S x‖^(n+1) := by
  have u (x : X) : IsUnit (1-D x) := by rw [rep]; exact unit x
  have same : (fun x => Ring.inverse (1-D x)) = S := by
    funext x
    rw [rep,← defS]
  obtain ⟨C,hC,bd⟩ := inverse_one_sub_linear D small u n
  refine ⟨C,hC,?_⟩
  intro x
  have h := bd x
  rw [same,rep,← defS] at h
  exact h

end
end Conformal49.InverseJetBounds
