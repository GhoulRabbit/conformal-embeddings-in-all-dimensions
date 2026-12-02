import Schlafli.PrincipalRateBound
import Schlafli.PhysicalGeneratorBridge
import Schlafli.GeometricTorusStability

namespace Schlafli.ActualTorusStability
set_option maxHeartbeats 1600000
open Set MeasureTheory GeometricSymbolEnergy TorusEvolutionEnergy PhysicalGalerkin
open ThreeMovingPencil ThreeMovingGeometry FrequencyGain FourierCoupling
open FiniteHilbertEnergy FilteredEvolution
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def symbol (z : Jet) (w : Freq → Transverse) (basis : ι → Op Hilbert)
    (f : ι → Direction → ℝ → ℝ → ℂ) (d k : Freq) : Op Hilbert :=
  (if d=0 then SpatialAdjoint.operator (SpatialAdjoint.gram (normalized z (w k))) else 0) +
    symbolCoeff basis f d (w k)

theorem energy_kernel (z : Jet) (w : Freq → Transverse) (basis : ι → Op Hilbert)
    (f : ι → Direction → ℝ → ℝ → ℂ) :
    PrincipalProduction.hermitianPart (qCell (symbol z w basis f)) = geometricField z w basis f := by
  funext m k
  unfold PrincipalProduction.hermitianPart PrincipalProduction.dagger qCell symbol
    geometricField symKernel CutoffCommutator.symCell
  by_cases same : k=m
  · subst k
    simp only [sub_self, if_true, map_add, SpatialAdjoint.self_adjoint_energy]
    module
  · have a : m-k ≠ 0 := sub_ne_zero.mpr (Ne.symm same)
    have b : k-m ≠ 0 := sub_ne_zero.mpr same
    simp only [if_neg same, if_neg a, if_neg b, zero_add]

def sigma (N : ℝ) (m : Freq) : ℝ := profile (N⁻¹ • CutoffCommutator.coord m)
def modeSigma (N : ℝ) (m : Mode) : ℝ := sigma N (pair m)

private theorem mode_pair (m : Mode) : mode (pair m) = m := by ext i; fin_cases i <;> rfl
private theorem pair_mode (m : Freq) : pair (mode m) = m := by cases m; rfl

theorem true_weight (W : Finset Mode) (N : ℝ) (out : ∀ n ∉ positions W, sigma N n = 0) :
    PhysicalGeneratorBridge.weight W (modeSigma N) = sigma N := by
  funext m
  by_cases hm : mode m ∈ W
  · simp [PhysicalGeneratorBridge.weight, modeSigma, hm, pair_mode]
  · have hnot : m ∉ positions W := by
      rintro hin
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hin
      exact hm ((mode_pair n).symm ▸ hn)
    simp [PhysicalGeneratorBridge.weight, hm, out m hnot]

theorem lower_mass (W : Finset Mode) (N : ℝ) (B : Block) {b : ℝ} (hb : 0 ≤ b)
    (dec : ∀ d, ‖PhysicalGeneratorBridge.matrixCoeff B d‖ ≤ b*FourierSchur.latticeWeight 4 d)
    (out : ∀ n ∉ positions W, sigma N n=0) (u : Freq → Hilbert) :
    GalerkinCoercivity.mass (positions W) (applyK (positions W) (PhysicalGeneratorBridge.lower W (modeSigma N) B) u)
      ≤ (b*radius4)^2 * GalerkinCoercivity.mass (positions W) u := by
  apply FourierSchur.polynomial_lattice_l2 (by decide : 3 ≤ 4) hb
  intro m _ k _
  unfold PhysicalGeneratorBridge.lower
  rw [true_weight W N out, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hm : sigma N m ∈ Icc (0:ℝ) 1 := profile_range _
  have hk : sigma N k ∈ Icc (0:ℝ) 1 := profile_range _
  rw [abs_of_nonneg (mul_nonneg hm.1 hk.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hm.2 hk.1 hk.2)).trans (dec _)

private theorem rate_add (W : Finset Freq) (S P Q : Kernel Hilbert) (u : Freq → Hilbert) :
    spatialRate W S u (applyK W (fun m k => P m k+Q m k) u) =
    spatialRate W S u (applyK W P u) + spatialRate W S u (applyK W Q u) := by
  simp only [spatialRate, GalerkinCoercivity.quadratic, applyK, ContinuousLinearMap.add_apply,
    Finset.sum_add_distrib, map_add, inner_add_left, inner_add_right, Complex.add_re]
  ring

/-- For an actual physical state, the matrix coefficient of B supplies its
own zeroth-order estimate and the coefficient of A supplies its principal
estimate. No inequality on energy production is assumed. -/
theorem actual_rate (W : Finset Mode) {N : ℝ} (hn : 1 ≤ N) (out : ∀ n ∉ positions W, sigma N n=0)
    (z : Jet) (w : Freq → Transverse) (basis : ι → Op Hilbert) (f : ι → Direction → ℝ → ℝ → ℂ)
    (A : Fin 2 → Block) (B : Block) (u : State W)
    {v : Freq → ℝ} (hv : Bounds (symbol z w basis f) v) (vs : Summable v)
    (asum : Summable (FourierCoupling.mass (PhysicalGeneratorBridge.principalCoeff A)))
    (cancel : ∀ m k, HasSum (fun c => principal (PhysicalGeneratorBridge.principalCoeff A) (symbol z w basis f) c m k) 0)
    {C a b M : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ M)
    (dh : ∀ d k, ‖symbol z w basis f d k‖ ≤ C*FourierSchur.latticeWeight 4 d)
    (dp : ∀ m k, ‖PrincipalRateBound.P (PhysicalGeneratorBridge.principalCoeff A) m k‖ ≤
      a*CutoffCommutator.weight k*FourierSchur.latticeWeight 4 (m-k))
    (db : ∀ d, ‖PhysicalGeneratorBridge.matrixCoeff B d‖ ≤ b*FourierSchur.latticeWeight 4 d)
    (sbound : ∀ y, GalerkinCoercivity.mass (positions W) (applyK (positions W) (geometricField z w basis f) y) ≤
      M^2*GalerkinCoercivity.mass (positions W) y) :
    let R := ∑' d, FourierSchur.latticeWeight 3 d
    let L := (∑' c, FourierCoupling.mass (PhysicalGeneratorBridge.principalCoeff A) c)*(∑' d, v d)
    spatialRate (positions W) (geometricField z w basis f) (blocks u)
      (blocks (velocity (modeSigma N) A B u)) ≤
      (L + 2*(4*C*R)*(a*R) + M*(1+(b*radius4)^2))*GalerkinCoercivity.mass (positions W) (blocks u) := by
  intro R L
  let S := geometricField z w basis f
  let D := PhysicalGeneratorBridge.lower W (modeSigma N) B
  let p := PrincipalProduction.generator (sigma N) (PhysicalGeneratorBridge.principalCoeff A)
  let y := applyK (positions W) D (blocks u)
  have dl := lower_mass W N B hb db out (blocks u)
  have b1 := cross (positions W) S (blocks u) y hm (sbound (blocks u))
  have b2 := cross (positions W) S y (blocks u) hm (sbound y)
  have low : spatialRate (positions W) S (blocks u) y ≤ M*(1+(b*radius4)^2)*GalerkinCoercivity.mass (positions W) (blocks u) := by
    unfold spatialRate
    change GalerkinCoercivity.mass (positions W) y ≤ _ at dl
    nlinarith only [b1,b2,mul_le_mul_of_nonneg_left dl hm]
  have high := PrincipalRateBound.uniform_principal (positions W) (PhysicalGeneratorBridge.principalCoeff A)
    (symbol z w basis f) (blocks u) hv vs asum (fun m _ k _ => cancel m k) hc ha hn dh (fun m k _ => dp m k) out
  rw [energy_kernel] at high
  have phys : blocks (velocity (modeSigma N) A B u) = applyK (positions W) (fun m k => p m k+D m k) (blocks u) := by
    funext m
    rw [PhysicalGeneratorBridge.blocks_velocity, true_weight W N out]
  rw [phys, rate_add]
  change spatialRate (positions W) S (blocks u) (applyK (positions W) p (blocks u)) +
    spatialRate (positions W) S (blocks u) y ≤ _
  change spatialRate (positions W) S (blocks u) (applyK (positions W) p (blocks u)) ≤
    (L + 2*(4*C*R)*(a*R))*_ at high
  linarith only [high,low]

#print axioms energy_kernel
#print axioms actual_rate

/-- Uniform spatial Fourier data of the specified physical coefficient fields
on the time interval. The only sum in the constants is the product of symbol
and coefficient masses; all the coefficients below are fixed by the fields. -/
structure FourierControl (I : Set ℝ) (z : Jet) (w : Freq → Transverse)
    (basis : ι → Op Hilbert) (F : ℝ → ι → Direction → ℝ → ℝ → ℂ)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) where
  v : ℝ → Freq → ℝ
  cH : ℝ
  cA : ℝ
  cB : ℝ
  cMass : ℝ
  posH : 0 ≤ cH
  posA : 0 ≤ cA
  posB : 0 ≤ cB
  posMass : 0 ≤ cMass
  symbolBound : ∀ t ∈ I, Bounds (symbol z w basis (F t)) (v t)
  symbolSum : ∀ t ∈ I, Summable (v t)
  coeffSum : ∀ t ∈ I, Summable (FourierCoupling.mass (PhysicalGeneratorBridge.principalCoeff (A t)))
  masses : ∀ t ∈ I, (∑' c, FourierCoupling.mass (PhysicalGeneratorBridge.principalCoeff (A t)) c) *
    (∑' d, v t d) ≤ cMass
  cancellation : ∀ t ∈ I, ∀ m k, HasSum (fun c => principal (PhysicalGeneratorBridge.principalCoeff (A t))
    (symbol z w basis (F t)) c m k) 0
  decayH : ∀ t ∈ I, ∀ d k, ‖symbol z w basis (F t) d k‖ ≤ cH*FourierSchur.latticeWeight 4 d
  decayA : ∀ t ∈ I, ∀ m k, ‖PrincipalRateBound.P (PhysicalGeneratorBridge.principalCoeff (A t)) m k‖ ≤
    cA*CutoffCommutator.weight k*FourierSchur.latticeWeight 4 (m-k)
  decayB : ∀ t ∈ I, ∀ d, ‖PhysicalGeneratorBridge.matrixCoeff (B t) d‖ ≤ cB*FourierSchur.latticeWeight 4 d

/-- Uniform low-order energy for the actual physical Galerkin solution with
the smooth profile. The constants precede the window, cutoff and initial state. -/
theorem stable {t₀ t₁ : ℝ} (hab : t₀ < t₁) (z : Jet) (hz : Good z) (w : Freq → Transverse)
    (hw : ∀ k, w k ∈ directions) (basis : ι → Op Hilbert)
    (F Ft : ℝ → ι → Direction → ℝ → ℝ → ℂ) (C T : ι → ℝ) (hc : ∀ i, 0 ≤ C i)
    (ht : ∀ i, 0 ≤ T i) (small : (∑ i, C i*‖basis i‖)*radius4 ≤ 81/1600)
    (cont : ∀ t i k, Continuous (F t i (w k)).uncurry)
    (reg : ∀ t ∈ Icc t₀ t₁, ∀ i k, PeriodicFour (F t i (w k)) (C i))
    (regt : ∀ t ∈ Icc t₀ t₁, ∀ i k, PeriodicFour (Ft t i (w k)) (T i))
    (contFt : ∀ i k, Continuous (fun p : ℝ × (ℝ × ℝ) => Ft p.1 i (w k) p.2.1 p.2.2))
    (der : ∀ t ∈ Icc t₀ t₁, ∀ i k, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => F r i (w k) x y) (Ft t i (w k) x y) (Icc t₀ t₁) t)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc t₀ t₁))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc t₀ t₁))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc t₀ t₁))
    (h : FourierControl (Icc t₀ t₁) z w basis F A B) :
    ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ ∀ (W : Finset Mode) {N : ℝ}, 1 ≤ N →
      (∀ n ∉ positions W, sigma N n=0) → ∀ x₀ : State W,
      ∃ u : ℝ → State W, u t₀=x₀ ∧ ContDiffOn ℝ Order u (Icc t₀ t₁) ∧
        (∀ r ∈ Icc t₀ t₁, HasDerivWithinAt u
          (velocity (modeSigma N) (A r) (B r) (u r)+force (modeSigma N) (f r)) (Icc t₀ t₁) r) ∧
        ∀ t ∈ Icc t₀ t₁, (81/1600:ℝ)*GalerkinCoercivity.mass (positions W) (blocks (u t)) ≤
          Real.exp (K*(t-t₀))*GalerkinCoercivity.quadratic (positions W) (blocks x₀)
            (applyK (positions W) (geometricField z w basis (F t₀)) (blocks x₀)) +
          ∫ r in t₀..t, Real.exp (K*(t-r))*(M*GalerkinCoercivity.mass (positions W)
            (blocks (force (W:=W) (modeSigma N) (f r)))) := by
  obtain ⟨M₀,hm₀,field⟩ := uniform_fields z hz w hw basis C hc small
  let R := ∑' d, FourierSchur.latticeWeight 3 d
  let H := h.cMass+2*(4*h.cH*R)*(h.cA*R)+M₀*(1+(h.cB*radius4)^2)
  have hR : 0 ≤ R := tsum_nonneg (FourierSchur.latticeWeight_nonneg 3)
  have hH : 0 ≤ H := by
    have := h.posH
    have := h.posA
    have := h.posMass
    dsimp only [H]
    positivity
  obtain ⟨M,hm,bound⟩ := GeometricTorusStability.uniform hab z hz w hw basis F Ft C T hc ht small
    cont reg regt contFt der A B f ha hb hf hH
  let K := (H+(∑ i, T i*‖basis i‖)*radius4+M)/(81/1600:ℝ)
  have r4 : 0 ≤ radius4 := tsum_nonneg (FourierSchur.latticeWeight_nonneg 4)
  have sT : 0 ≤ ∑ i, T i*‖basis i‖ := Finset.sum_nonneg (fun i _ => mul_nonneg (ht i) (norm_nonneg _))
  refine ⟨K,M,by dsimp [K]; positivity,hm,?_⟩
  intro W N hn out x₀
  apply bound W (modeSigma N) x₀
  intro r hr y
  have e := actual_rate W hn out z w basis (F r) (A r) (B r) y (h.symbolBound r hr)
    (h.symbolSum r hr) (h.coeffSum r hr) (h.cancellation r hr) h.posH h.posA h.posB hm₀
    (h.decayH r hr) (h.decayA r hr) (h.decayB r hr)
    (fun v => (field (F r) (reg r hr) (positions W) v).2)
  apply e.trans
  have m : 0 ≤ GalerkinCoercivity.mass (positions W) (blocks y) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add_right (h.masses r hr) _) _) m

#print axioms stable
end
end Schlafli.ActualTorusStability
