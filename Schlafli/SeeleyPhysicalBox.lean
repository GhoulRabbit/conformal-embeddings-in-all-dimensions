import Schlafli.SeeleyFourierNorm
import Schlafli.SeeleyLocalRepresentative

namespace Schlafli.SeeleyNewtonTorus
open MeasureTheory Set Filter Function SeeleyCube NewtonFourierTail NewtonTorusSmoothing PeriodicTameLimit
open scoped ENNReal NNReal Topology ContDiff
noncomputable section

theorem chart_centered (x : P) : chart (centered x)=x := by
  funext i; simp only [chart,centered]; ring

theorem chart_update (x : P) (j : Fin 3) (t : ℝ) :
    chart (update x j t) = update (chart x) j ((t-1/2)/64) := by
  funext l; by_cases h : l=j
  · subst l; simp [chart]
  · simp [chart,update_of_ne h]

theorem chart_cont : Continuous chart :=
  continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _

def chartPure {j : Fin 3} {f : P → ℂ} (a : Pure j f) : Pure j (f ∘ chart) where
  v k x := ((64:ℝ)⁻¹)^k • a.v k (chart x)
  zero := by funext x; simp [a.zero]
  cont k := ((a.cont k).comp chart_cont).const_smul _
  bounded k := by
    obtain ⟨A,b⟩ := a.bounded k
    exact ⟨‖((64:ℝ)⁻¹)^k‖*A,fun x => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))⟩
  d k x t := by
    have h : HasDerivAt (fun s : ℝ => (s-1/2)/64) ((64:ℝ)⁻¹) t := by
      simpa only [id_eq,one_div] using ((hasDerivAt_id t).sub_const (1/2:ℝ)).div_const 64
    have q := ((a.d k (chart x) ((t-1/2)/64)).scomp t h).const_smul (((64:ℝ)⁻¹)^k)
    simpa only [chart_update,pow_succ,Function.comp_def,smul_smul] using q

theorem unitProduct : unitCube = Set.univ.pi (fun _ : Fin 3 => Icc (0:ℝ) 1) := by
  ext x; change (∀ i, x i∈Icc (0:ℝ) 1) ↔ ∀ i ∈ Set.univ, x i∈Icc (0:ℝ) 1
  simp only [Set.mem_univ,true_implies]

theorem unitLebesgue : boxMeasure ∅ = (volume : Measure P).restrict unitCube := by
  change Measure.pi (marginal ∅) = (Measure.pi (fun _ : Fin 3 => (volume:Measure ℝ))).restrict unitCube
  rw [unitProduct,Measure.restrict_pi_pi]; rfl

theorem unit_measurable : MeasurableSet unitCube := by
  rw [unitProduct]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem centered_preimage : centered ⁻¹' unitCube=domain := by
  ext x; constructor <;> intro h i <;> have a := (h i).1 <;> have b := (h i).2
  · change -(1:ℝ)/128 ≤ x i ∧ x i ≤ 1/128; change 0 ≤ 64*x i+1/2 at a; change 64*x i+1/2 ≤ 1 at b
    constructor <;> linarith
  · change 0 ≤ 64*x i+1/2 ∧ 64*x i+1/2 ≤ 1
    constructor <;> linarith

theorem sameBox (g : P → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in domain, g (centered x)) = jac * ∫⁻ y, g y ∂boxMeasure ∅ := by
  rw [unitLebesgue,←centered_preimage,←lintegral_map hg continuous_centered.measurable,
    ← Measure.restrict_map continuous_centered.measurable unit_measurable,centeredMeasure,Measure.restrict_smul,
    lintegral_smul_measure]; rfl

theorem jac_nonzero : jac≠0 := by unfold jac; positivity

theorem chartMassBound {f : P → ℂ} {i : Fin 3} (a : Pure i f) (l : ℕ) :
    massBox ∅ ((chartPure a).v l) ≤ jac⁻¹ * ∫⁻ x in domain, ‖a.v l x‖ₑ^2 := by
  have h := sameBox (fun y => ‖(chartPure a).v l y‖ₑ^2) (((chartPure a).cont l).enorm.measurable.pow_const 2)
  change _ = jac*massBox ∅ ((chartPure a).v l) at h
  have bound : (∫⁻ x in domain, ‖(chartPure a).v l (centered x)‖ₑ^2) ≤ ∫⁻ x in domain, ‖a.v l x‖ₑ^2 := by
    apply lintegral_mono; intro x
    change ‖((64:ℝ)⁻¹)^l • a.v l (chart (centered x))‖ₑ^2 ≤ _
    rw [chart_centered,enorm_smul]
    refine pow_le_pow_left' (mul_le_of_le_one_left (zero_le _) ?_) _
    rw [enorm_pow]; exact pow_le_one₀ (zero_le _) (by norm_num [Real.enorm_eq_ofReal_abs,abs_of_pos (by norm_num : 0 < (1/64:ℝ))])
  calc
    _ = jac⁻¹*(jac*massBox ∅ ((chartPure a).v l)) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel jac_nonzero ENNReal.ofReal_ne_top,one_mul]
    _ ≤ _ := mul_le_mul_left' (h.ge.trans bound) _

def derivative (f : P → ℂ) (i : Fin 3) (k : ℕ) (x : P) :=
  iteratedDeriv k (fun t => f (update x i t)) (x i)
def physicalGrade (f : P → ℂ) (k : ℕ) :=
  ∑ i : Fin 3, ∑ l ∈ Finset.range (k+1), ∫⁻ x in domain, ‖derivative f i l x‖ₑ^2

theorem pure_deriv (f : P → ℂ) (i : Fin 3) (a : Pure i f) (k : ℕ) (x : P) :
    derivative f i k x = a.v k x := by
  have g : iteratedDeriv k (fun t => f (update x i t)) = fun t => a.v k (update x i t) := by
    induction k with
    | zero => simp [a.zero]
    | succ k ih => rw [iteratedDeriv_succ,ih]; funext t; exact (a.d k x t).deriv
  simpa only [derivative,g,update_eq_self] 

theorem physicalFourier (k : ℕ) : ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ (f : P → ℂ)
    (hf : ContDiff ℝ ∞ f), HasCompactSupport f → ENNReal.ofReal (en k (coeff (field f hf.continuous))) ≤
      C * physicalGrade f k := by
  obtain ⟨D,hD,bd⟩ := fourierEnergyBound k
  exact ⟨D*jac⁻¹,ENNReal.mul_lt_top hD (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr jac_nonzero)),by
    intro f hf hc
    let a := fun i => Classical.choice (smoothPure f hf hc i)
    refine (bd f hf.continuous (fun i => chartPure (a i))).trans ?_
    rw [mul_assoc]; apply mul_le_mul_left'
    unfold sourceGrade physicalGrade; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; unfold grade; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro l _
    simpa only [pure_deriv f i (a i)] using chartMassBound (a i) l⟩

#print axioms physicalFourier
end
end Schlafli.SeeleyNewtonTorus
