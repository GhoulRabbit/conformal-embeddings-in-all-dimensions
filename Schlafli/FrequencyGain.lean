import Schlafli.FourierCoupling
import Schlafli.CutoffCommutator
import Schlafli.TorusOperation

namespace Schlafli.FrequencyGain
open FourierCoupling FourierSchur CutoffCommutator FourierShifts
noncomputable section
abbrev Lattice := ℤ × ℤ
abbrev Direction := ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem spatial_norm (a : Lattice) : ‖coord a‖ = ((max a.1.natAbs a.2.natAbs : ℕ):ℝ) := by
  simp [coord,Prod.norm_def,Real.norm_eq_abs,Nat.cast_max,Int.cast_natAbs]

private theorem weight_identity (a : Lattice) : (1+‖coord a‖)*latticeWeight 4 a = latticeWeight 3 a := by
  rw [spatial_norm]; unfold latticeWeight
  have h : (0:ℝ)<1+((max a.1.natAbs a.2.natAbs:ℕ):ℝ) := by positivity
  field_simp; ring

private theorem freq_norm (j : Fin 2) (k : Lattice) : |freq j k| ≤ ‖coord k‖ := by
  rw [Prod.norm_def]; by_cases h : j=0 <;> simp [freq,h,coord,Real.norm_eq_abs]

private theorem norm_size (k : Lattice) : ‖coord k‖ ≤ size k := by
  rw [Prod.norm_def]; simp only [coord,size,Real.norm_eq_abs]
  exact max_le (by linarith [abs_nonneg (k.2:ℝ)]) (by linarith [abs_nonneg (k.1:ℝ)])

def envelope (C L : ℝ) (a : Lattice) : ℝ := (2*(C+L))*latticeWeight 3 a

/-- The spatial Fourier index is a; the symbol direction is a continuous
parameter. The origin may have its own assigned symbol value. All three
Schur inequalities follow from fourth-order spatial decay of values and
of Lipschitz differences on the unit sphere. -/
theorem from_sphere (H : Lattice → Direction → Op E) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (decay : ∀ a d, ‖H a d‖ ≤ C*latticeWeight 4 a)
    (hom : ∀ a d, d ≠ 0 → H a d = H a (unit d))
    (lip : ∀ a x y, ‖x‖=1 → ‖y‖=1 →
      ‖H a x-H a y‖ ≤ (L*latticeWeight 4 a)*‖x-y‖) :
    Bounds (fun a k => H a (coord k)) (envelope C L) ∧ Summable (envelope C L) := by
  have w4 (a : Lattice) := latticeWeight_nonneg 4 a
  have w3 (a : Lattice) := latticeWeight_nonneg 3 a
  have w43 (a : Lattice) : latticeWeight 4 a ≤ latticeWeight 3 a := by
    rw [← weight_identity]; nlinarith [mul_nonneg (norm_nonneg (coord a)) (w4 a)]
  have factor {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 2*(C+L)) (a : Lattice) :
      q*latticeWeight 4 a ≤ envelope C L a :=
    (mul_le_mul_of_nonneg_left (w43 a) hq).trans (mul_le_mul_of_nonneg_right h (w3 a))
  refine ⟨⟨fun a k => (decay a _).trans (factor hC (by linarith) a),?_,?_⟩,
    (latticeWeight_summable (by decide : 3 ≤ 3)).mul_left _⟩
  · intro j a k
    calc
      _ ≤ (1+‖coord a‖)*(C*latticeWeight 4 a) :=
        mul_le_mul (by linarith [freq_norm j a]) (decay _ _) (norm_nonneg _) (by positivity)
      _ = C*latticeWeight 3 a := by rw [← weight_identity]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : C ≤ 2*(C+L)) (w3 a)
  · intro j a k b
    have at0 (d : Direction) : ‖H a d-H a 0‖ ≤ (2*C)*latticeWeight 4 a := by
      linarith [norm_sub_le (H a d) (H a 0),decay a d,decay a 0]
    have s := symbol_shift (H a) (mul_nonneg hL (w4 a)) (mul_nonneg (by positivity) (w4 a))
      (hom a) (lip a) at0 (coord k) (coord (k+b))
    have d : coord k-coord (k+b) = -coord b := by ext <;> simp [coord]
    rw [d,norm_neg,norm_sub_rev (H a (coord k))] at s
    have coeff : max (2*(L*latticeWeight 4 a)) (2*C*latticeWeight 4 a) ≤ envelope C L a := by
      apply max_le
      · rw [← mul_assoc]; exact factor (by positivity) (by linarith) _
      · exact factor (by positivity) (by linarith) _
    exact (mul_le_mul_of_nonneg_right (freq_norm j k) (norm_nonneg _)).trans <| s.trans
      (mul_le_mul coeff (norm_size b) (norm_nonneg _) (mul_nonneg (by linarith) (w3 a)))

#print axioms from_sphere

open Set TorusCoefficientDecay
open scoped Interval

/-- Only the two pure fourth derivatives and the zeroth-order bound enter
the scalar Fourier estimate. -/
structure PeriodicFour (f : ℝ → ℝ → ℂ) (C : ℝ) : Prop where
  reg : ContDiff ℝ 4 f.uncurry
  px : ∀ y, Function.Periodic (fun x => f x y) 1
  py : ∀ x, Function.Periodic (f x) 1
  val : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖f x y‖ ≤ C
  dx : ∀ y ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDeriv 4 (fun z => f z y) x‖ ≤ C
  dy : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖iteratedDeriv 4 (f x) y‖ ≤ C

private theorem waveC (n : ℤ) : Continuous (wave n) :=
  (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)

private theorem coeff_sub (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff (fun x => f x-g x) n = coeff f n-coeff g n := by
  simp only [coeff_integral,mul_sub]
  exact intervalIntegral.integral_sub (((waveC n).mul hf).intervalIntegrable _ _)
    (((waveC n).mul hg).intervalIntegrable _ _)

private theorem coeff₂_sub {f g : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) (a : Lattice) :
    coeff₂ (fun x y => f x y-g x y) a.1 a.2 = coeff₂ f a.1 a.2-coeff₂ g a.1 a.2 := by
  have sliceC (f : ℝ → ℝ → ℂ) (h : Continuous f.uncurry) :
      Continuous (fun x => coeff (f x) a.2) := by
    simp only [coeff_integral]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((waveC _).comp continuous_snd).mul h
  simp only [coeff₂]
  have s (x : ℝ) := coeff_sub (f x) (g x) (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) a.2
  simp_rw [s]
  exact coeff_sub _ _ (sliceC f hf) (sliceC g hg) _

private theorem four_decay {f : ℝ → ℝ → ℂ} {C : ℝ} (h : PeriodicFour f C) (a : Lattice) :
    ‖coeff₂ f a.1 a.2‖ ≤ C*latticeWeight 4 a := by
  simpa [latticeWeight,Int.cast_natAbs,Nat.cast_max,div_eq_mul_inv] using
    periodic_field_decay h.reg h.px h.py h.val h.dx h.dy a.1 a.2

variable {ι : Type*} [Fintype ι]
def symbolCoeff (B : ι → Op E) (f : ι → Direction → ℝ → ℝ → ℂ) (a : Lattice) (d : Direction) :
    Op E := ∑ i, coeff₂ (f i d) a.1 a.2 • B i

private theorem matrix_bound (B : ι → Op E) (c : ι → ℂ) (C : ι → ℝ) (r : ℝ)
    (hc : ∀ i, ‖c i‖ ≤ C i*r) :
    ‖∑ i, c i • B i‖ ≤ (∑ i, C i*‖B i‖)*r := by
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul (c i) (B i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

/-- Absolute decay of the Fourier matrix obtained by integrating a spatial
matrix field component by component. The bounds on the right are physical
derivative bounds at the stated direction. -/
theorem symbolCoeff_decay (B : ι → Op E) (f : ι → Direction → ℝ → ℝ → ℂ)
    (C : ι → ℝ) (a : Lattice) (d : Direction)
    (reg : ∀ i, PeriodicFour (f i d) (C i)) :
    ‖symbolCoeff B f a d‖ ≤ (∑ i, C i*‖B i‖)*latticeWeight 4 a :=
  matrix_bound B _ C _ (fun i => four_decay (reg i) a)
/-- For each matrix entry, the only bounds required are measured in
physical space on the unit square. B may be the nine matrix units.
Plane-wave Fourier integrals account for both coefficient estimates. -/
theorem from_periodic_fields (B : ι → Op E) (f : ι → Direction → ℝ → ℝ → ℂ)
    (C L : ι → ℝ) (cpos : ∀ i, 0 ≤ C i) (lpos : ∀ i, 0 ≤ L i)
    (reg : ∀ i d, PeriodicFour (f i d) (C i))
    (radial : ∀ i d, d ≠ 0 → f i d = f i (unit d))
    (diff : ∀ i p q, ‖p‖=1 → ‖q‖=1 →
      PeriodicFour (fun x y => f i p x y-f i q x y) (L i*‖p-q‖)) :
    let v := envelope (∑ i, C i*‖B i‖) (∑ i, L i*‖B i‖)
    Bounds (fun a k => symbolCoeff B f a (coord k)) v ∧ Summable v := by
  apply from_sphere (symbolCoeff B f) (Finset.sum_nonneg (fun i _ => mul_nonneg (cpos i) (norm_nonneg _)))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (lpos i) (norm_nonneg _)))
  · intro a d
    exact matrix_bound _ _ C _ (fun i => four_decay (reg i d) a)
  · intro a d hd
    unfold symbolCoeff
    simp_rw [radial _ d hd]
  · intro a p q hp hq
    unfold symbolCoeff
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [mul_assoc]
    apply matrix_bound _ _ L
    intro i
    rw [← coeff₂_sub (reg i p).reg.continuous (reg i q).reg.continuous a]
    exact (four_decay (diff i p q hp hq) a).trans_eq (by ring)

#print axioms from_periodic_fields
end
end Schlafli.FrequencyGain

