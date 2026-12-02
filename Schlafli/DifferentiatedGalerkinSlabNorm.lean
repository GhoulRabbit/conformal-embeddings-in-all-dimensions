import Schlafli.DifferentiatedGalerkinActualNorm
import Mathlib.Data.Real.Pointwise

namespace Schlafli.DifferentiatedGalerkinSlabNorm
open Set MeasureTheory DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open DifferentiatedGalerkinSobolev DifferentiatedGalerkinTimeIntegral
open scoped Pointwise
noncomputable section

/-- Exact homogeneity in the low-order forcing norm, including zero forcing. -/
theorem third_factor (a b c M G H low E₃ F₃ : ℝ) (h : 0≤F₃) :
    thirdCeiling a b c M G H low E₃ F₃ = F₃*thirdCeiling a b c M G H low E₃ 1 := by
  let g := fun r => estimate a b c M G H low 2 E₃ E₃ 1 1 r/c
  have eq (r : ℝ) : estimate a b c M G H low 2 E₃ E₃ F₃ F₃ r/c = F₃*(g r) := by
    dsimp [g]; rw [factor,factor]; ring
  unfold thirdCeiling
  simp_rw [eq]
  change sSup ((fun r => F₃*(g r)) '' Icc a b) = F₃*sSup (g '' Icc a b)
  rw [show (fun r => F₃*(g r)) '' Icc a b = F₃ • (g '' Icc a b) by
    ext x; constructor
    · rintro ⟨r,hr,rfl⟩; exact ⟨g r,⟨r,hr,rfl⟩,rfl⟩
    · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩; exact ⟨r,hr,rfl⟩,Real.sSup_smul_of_nonneg h]
  rfl

theorem third_nonneg (a b c M G H low E₃ F₃ : ℝ) (ab : a≤b) :
    0≤thirdCeiling a b c M G H low E₃ F₃ := by
  let g := fun r => estimate a b c M G H low 2 E₃ E₃ F₃ F₃ r/c
  have cg : Continuous g := by
    change Continuous fun t : ℝ => gronwallBound _ _ _ (t-a)/c
    apply Continuous.div_const
    exact (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gronwallBound _ _ _ t).continuousAt).comp
      (continuous_id.sub continuous_const)
  have le := le_csSup (isCompact_Icc.bddAbove_image cg.continuousOn)
    (mem_image_of_mem g (left_mem_Icc.mpr ab))
  have gz : g a=0 := by simp [g,estimate,gronwallBound_x0]
  rw [gz] at le
  exact le

/-- The weighted time integral is bounded by ordinary L²-in-time, Hᵐ-in-space data.
E and F denote squared norms; the low forcing occurs exactly once. -/
theorem integral_le {a b c M G H low E₃ F₃ : ℝ} (d : ℕ) (hM : 0≤M) (hF₃ : 0≤F₃)
    (E F : ℝ → ℝ) (cE : ContinuousOn E (Icc a b)) (cF : ContinuousOn F (Icc a b))
    (nE : ∀ r∈Icc a b, 0≤E r) (nF : ∀ r∈Icc a b, 0≤F r) (t : ℝ) (ht : t∈Icc a b) :
    let K := (G+H+M+M*(2*scale d*low))/c
    let L := thirdCeiling a b c M G H low E₃ 1
    integralBound a b c M G H low E₃ F₃ d E F t ≤
      (Real.exp (|K| *(b-a))*(M*2)) *
        ((scale d*matrixFactor*L)*F₃*(∫ r in a..b,E r)+(∫ r in a..b,F r)) := by
  let K := (G+H+M+M*(2*scale d*low))/c
  let C := scale d*matrixFactor*thirdCeiling a b c M G H low E₃ F₃
  let D := Real.exp (|K| *(b-a))*(M*2)
  let q := fun r => C*E r+F r
  have ab := ht.1.trans ht.2
  have sc : 0≤scale d := by unfold scale; positivity
  have rad : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (TorusEvolutionEnergy.pair k)
  have mf : 0≤matrixFactor := by unfold matrixFactor; positivity
  have cn : 0≤C := mul_nonneg (mul_nonneg sc mf) (third_nonneg _ _ _ _ _ _ _ _ _ ab)
  have cq : ContinuousOn q (Icc a b) := (continuousOn_const.mul cE).add cF
  have whole : IntervalIntegrable q volume a b := cq.intervalIntegrable_of_Icc ab
  have qn (r) (hr : r∈Icc a b) : 0≤q r := add_nonneg (mul_nonneg cn (nE r hr)) (nF r hr)
  have sub : Icc a t⊆Icc a b := Icc_subset_Icc_right ht.2
  have e (r) (hr : r∈Icc a t) : Real.exp (K*(t-r))≤Real.exp (|K| *(b-a)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul (le_abs_self K) (by linarith [hr.1,ht.2]) (sub_nonneg.mpr hr.2) (abs_nonneg _)
  have cq' : ContinuousOn q (Icc a t) := cq.mono sub
  have ce : Continuous (fun r : ℝ => Real.exp (K*(t-r))) := by fun_prop
  have left : IntervalIntegrable (fun r => Real.exp (K*(t-r))*(M*(2*q r))) volume a t :=
    (ce.continuousOn.mul (continuousOn_const.mul (continuousOn_const.mul cq'))).intervalIntegrable_of_Icc ht.1
  have dnn : 0≤D := by dsimp [D]; positivity
  have dom := intervalIntegral.integral_mono_on ht.1 left
    ((continuousOn_const.mul cq').intervalIntegrable_of_Icc ht.1 (μ:=volume) :
      IntervalIntegrable (fun r => D*q r) volume a t) (fun r hr =>
      calc _ ≤ Real.exp (|K| *(b-a))*(M*(2*q r)) := mul_le_mul_of_nonneg_right (e r hr) (by have := qn r (sub hr); positivity)
           _ = D*q r := by dsimp [D]; ring)
  rw [intervalIntegral.integral_const_mul] at dom
  have wide := intervalIntegral.integral_mono_interval (le_refl a) ht.1 ht.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => qn r ⟨hr.1.le,hr.2⟩) whole
  have last := dom.trans (mul_le_mul_of_nonneg_left wide dnn)
  change (∫ r in a..t, Real.exp (K*(t-r))*(M*(2*q r))) ≤ _
  refine last.trans_eq ?_
  dsimp [q]
  rw [intervalIntegral.integral_add ((continuousOn_const.mul cE).intervalIntegrable_of_Icc ab) (cF.intervalIntegrable_of_Icc ab),
    intervalIntegral.integral_const_mul]
  dsimp [D,C]
  rw [third_factor _ _ _ _ _ _ _ _ _ hF₃]
  ring

#print axioms integral_le
end
end Schlafli.DifferentiatedGalerkinSlabNorm
