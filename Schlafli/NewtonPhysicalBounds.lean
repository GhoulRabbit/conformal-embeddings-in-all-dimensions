import Schlafli.NewtonTorusSmoothing
import Schlafli.FiniteToSmooth

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Schlafli.NewtonPhysicalBounds
open NewtonFourierTail NewtonTorusSmoothing UnitAddTorus
open scoped BigOperators
noncomputable section
abbrev P := Fin 3 → ℝ
abbrev Inf := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)

def descend (x : P) : Torus := fun i => (x i : AddCircle (1:ℝ))
def phase (k : Mode) : P →L[ℝ] ℝ :=
  ∑ i : Fin 3, (k i : ℝ) • ContinuousLinearMap.proj i
def omega : ℂ := 2 * (Real.pi : ℂ) * Complex.I
def wave (c : ℂ) (x : ℝ) := c * Complex.exp (omega * (x : ℂ))
def term (c : ℂ) (k : Mode) : P → ℂ := wave c ∘ phase k
def lift (t : ℝ) (f : Field) (x : P) := smooth t f (descend x)

theorem phase_apply (k : Mode) (x : P) : phase k x = ∑ i, (k i : ℝ)*x i := by
  simp [phase,ContinuousLinearMap.sum_apply, smul_eq_mul]

theorem phase_bound (k : Mode) : ‖phase k‖ ≤ weight k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (weight_nonneg _)
  intro x
  rw [phase_apply]
  calc
    _ ≤ ∑ i, ‖(k i : ℝ)*x i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |(k i : ℝ)| * ‖x‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul,Real.norm_eq_abs (k i : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul,weight,add_mul]; linarith [norm_nonneg x]

theorem term_eq (c : ℂ) (k : Mode) (x : P) : term c k x = c * mFourier k (descend x) := by
  unfold term wave mFourier
  simp only [Function.comp_apply,phase_apply,ContinuousMap.coe_mk,descend, fourier_coe_apply,div_one]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  simp [omega, mul_assoc]

theorem term_smooth (c : ℂ) (k : Mode) {n : WithTop ℕ∞} : ContDiff ℝ n (term c k) :=
  (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)).comp (phase k).contDiff

private theorem wave_jet (j : ℕ) (c : ℂ) : iteratedDeriv j (wave c) = wave (c*omega^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have h := ((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul omega).cexp.const_mul (c*omega^j)
    convert h.deriv using 1
    simp [wave,pow_succ]
    ring

theorem term_bound (j : ℕ) (c : ℂ) (k : Mode) (x : P) :
    ‖iteratedFDeriv ℝ j (term c k) x‖ ≤ ‖c‖ * ‖omega‖^j * weight k^j := by
  have hw : ContDiff ℝ j (wave c) := contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  rw [term,(phase k).iteratedFDeriv_comp_right hw x le_rfl]
  refine ((iteratedFDeriv ℝ j (wave c) (phase k x)).norm_compContinuousLinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,wave_jet]
  have hmod : ‖Complex.exp (omega * ((phase k x : ℝ) : ℂ))‖=1 := by
    rw [Complex.norm_exp]
    simp [omega,Complex.mul_re,Complex.mul_im]
  simp only [wave,norm_mul,norm_pow,hmod,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (phase_bound _) _) (by positivity)

theorem lift_sum (t : ℝ) (f : Field) :
    lift t f = fun x => ∑ k ∈ modes t, term (coeff f k) k x := by
  funext x; simp [lift,smooth,ContinuousMap.sum_apply,term_eq]

theorem lift_smooth (t : ℝ) (f : Field) {n : WithTop ℕ∞} : ContDiff ℝ n (lift t f) := by
  rw [lift_sum]
  exact ContDiff.sum fun k _ => term_smooth _ _


private theorem mode_count (t : ℝ) (ht : 1 ≤ t) : ((modes t).card : ℝ) ≤ (5*t)^3 := by
  classical
  let s := Finset.Icc (-⌈t⌉) ⌈t⌉
  have h : (modes t).card ≤ (Fintype.piFinset (fun _ : Fin 3 => s)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Fintype.card_piFinset_const] at h
  have pos : 0 ≤ ⌈t⌉ := Int.ceil_nonneg (by linarith)
  have hi : ((s.card : ℤ) : ℝ) = 2*(⌈t⌉ : ℝ)+1 := by
    rw [show (s.card : ℤ) = ⌈t⌉ + 1 - -⌈t⌉ from Int.card_Icc_of_le _ _ (by omega)]
    push_cast; ring
  have hr : (s.card : ℝ) ≤ 5*t := by
    simp only [Int.cast_natCast] at hi
    linarith [Int.ceil_lt_add_one t]
  exact (show ((modes t).card : ℝ) ≤ (s.card : ℝ)^3 by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by positivity) hr 3)

private theorem coeff_le (f : Field) (k : Mode) : ‖coeff f k‖ ≤ normAt 0 f := by
  apply Real.le_sqrt_of_sq_le
  have h := (parseval_zero f).1.le_tsum k (fun i _ => by exact sq_nonneg _)
  simpa only [mass,pow_zero,one_mul] using h

theorem bernstein (j : ℕ) (t : ℝ) (ht : 1 ≤ t) (f : Field) (x : P) :
    ‖iteratedFDeriv ℝ j (lift t f) x‖ ≤ (125 * ‖omega‖^j) * t^(j+3) * normAt 0 (smooth t f) := by
  classical
  let B := normAt 0 (smooth t f)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have each (k : Mode) (hk : k ∈ modes t) : ‖coeff f k‖ ≤ B := by
    have h := coeff_le (smooth t f) k
    rwa [coeff_smooth,low,if_pos ((mem_modes _ _).1 hk)] at h
  rw [lift_sum]
  rw [iteratedFDeriv_sum (fun k (_ : k ∈ modes t) => (term_smooth (n:=(j:WithTop ℕ∞)) (coeff f k) k))]
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ modes t, B * ‖omega‖^j * t^j := Finset.sum_le_sum fun k hk =>
      (term_bound _ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (each k hk) (by positivity))
        (pow_le_pow_left₀ (weight_nonneg _) ((mem_modes _ _).1 hk) _) (pow_nonneg (weight_nonneg _) _) (by positivity))
    _ = ((modes t).card : ℝ) * (B * ‖omega‖^j * t^j) := by simp
    _ ≤ (5*t)^3 * (B * ‖omega‖^j * t^j) := mul_le_mul_of_nonneg_right (mode_count _ ht) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- An ordinary real function on the physical coordinate chart. For real data
the complex truncated value has zero imaginary part by smooth_real. -/
def realLift (t : ℝ) (f : Field) : P → ℝ := Complex.reCLM ∘ lift t f

theorem real_bernstein (j : ℕ) (t : ℝ) (ht : 1 ≤ t) (f : Field) (x : P) :
    ‖iteratedFDeriv ℝ j (realLift t f) x‖ ≤ (125 * ‖omega‖^j) * t^(j+3) * normAt 0 (smooth t f) := by
  rw [realLift,Complex.reCLM.iteratedFDeriv_comp_left ((lift_smooth t f (n:=(j:WithTop ℕ∞))).contDiffAt) le_rfl]
  refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  have hc : ‖Complex.reCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_
  rw [one_mul]
  exact bernstein _ _ ht _ _

/-- The low physical L² update bound plus tails of arbitrary order suffices
for all orders of the actual real-valued finite-step increments. -/
theorem increments {θ e : ℕ → ℝ} (R : FiniteToSmooth.FiniteEstimates θ e)
    (f : ℕ → Field) (scale : ∀ n, 1 ≤ θ n) {C : ℝ}
    (upd : ∀ m : ℕ, ∃ K : ℝ, ∀ n, R.guard n < R.ρ →
      normAt 0 (smooth (θ n) (f n)) ≤ C * (θ n)^2 * e n + K / (θ n)^m) :
    FiniteToSmooth.IncrementBounds R (fun n => realLift (θ n) (f n)) := by
  constructor
  · intro n; exact Complex.reCLM.contDiff.comp (lift_smooth _ _)
  · intro j
    obtain ⟨K,hK⟩ := upd (j+4)
    let B := 125*‖omega‖^j
    refine ⟨j+5,B*C,B*K,?_⟩
    intro n hn x
    have pos : 0 < θ n := lt_of_lt_of_le zero_lt_one (scale n)
    refine (real_bernstein j (θ n) (scale n) (f n) x).trans ?_
    change B*(θ n)^(j+3)*_ ≤ _
    refine (mul_le_mul_of_nonneg_left (hK n hn) (by dsimp [B]; positivity)).trans ?_
    apply le_of_eq
    simp only [pow_add]
    field_simp [pos.ne',pow_ne_zero j pos.ne'] <;> ring

/-- Uniform component estimates give the operator-norm estimate for the full
multilinear derivative of a vector-valued map, in the chart's sup norm. -/
private theorem vector_bound {m j : ℕ} (g : P → Fin m → ℝ) (x : P) {C : ℝ}
    (hg : ContDiff ℝ j g) (hc : 0 ≤ C)
    (h : ∀ i, ‖iteratedFDeriv ℝ j (fun y => g y i) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hc
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2
  intro i
  let p : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have eq : iteratedFDeriv ℝ j (fun y => g y i) x =
      p.compContinuousMultilinearMap (iteratedFDeriv ℝ j g x) :=
    p.iteratedFDeriv_comp_left hg.contDiffAt le_rfl
  have eval : (iteratedFDeriv ℝ j g x v) i = iteratedFDeriv ℝ j (fun y => g y i) x v := by rw [eq]; rfl
  rw [eval]
  exact ((iteratedFDeriv ℝ j (fun y => g y i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h i) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem vector_increments {m : ℕ} {θ e : ℕ → ℝ} (R : FiniteToSmooth.FiniteEstimates θ e)
    (f : ℕ → Fin m → Field) (scale : ∀ n, 1 ≤ θ n) {C : ℝ} (hC : 0 ≤ C)
    (upd : ∀ l : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n, R.guard n < R.ρ → ∀ i,
      normAt 0 (smooth (θ n) (f n i)) ≤ C*(θ n)^2*e n + K/(θ n)^l) :
    FiniteToSmooth.IncrementBounds R (fun n x i => realLift (θ n) (f n i) x) := by
  have sm (n : ℕ) (r : WithTop ℕ∞) : ContDiff ℝ r (fun x i => realLift (θ n) (f n i) x) :=
    contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (lift_smooth _ _)
  refine ⟨fun n => sm n _,?_⟩
  intro j
  obtain ⟨K,hK,h⟩ := upd (j+4)
  let B : ℝ := 125*‖omega‖^j
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨j+5,B*C,B*K,?_⟩
  intro n hn x
  have pos : 0 < θ n := lt_of_lt_of_le zero_lt_one (scale n)
  apply vector_bound _ x (sm n _) (add_nonneg (mul_nonneg (mul_nonneg hB hC)
    (mul_nonneg (pow_nonneg pos.le _) (R.nonneg n))) (div_nonneg (mul_nonneg hB hK) pos.le))
  intro i
  refine (real_bernstein j (θ n) (scale n) (f n i) x).trans ?_
  change B*(θ n)^(j+3)*_ ≤ _
  refine (mul_le_mul_of_nonneg_left (h n hn i) (by positivity)).trans ?_
  apply le_of_eq
  simp only [pow_add]
  field_simp [pos.ne',pow_ne_zero j pos.ne'] <;> ring

#print axioms lift_smooth
#print axioms bernstein
#print axioms increments
#print axioms vector_increments
end
end Schlafli.NewtonPhysicalBounds
