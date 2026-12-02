import Schlafli.PeriodicTameCommutator

namespace Schlafli.PeriodicTameLimit
open NewtonFourierTail NewtonTorusSmoothing PeriodicTameCommutator
open Filter
open scoped Topology
noncomputable section

def term (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (n h : Mode) : ℂ :=
  (symbol d j h (n-h) : ℂ) * a h * u (n-h)
def full (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (n : Mode) :=
  ∑' h, term a u d j n h

def en (j : ℕ) (a : Mode → ℂ) := ∑' k, mass j a k
def rhs (a u : Mode → ℂ) (d : ℕ) :=
  2*(C d)^2*latticeMass * (en 3 a * en (d+1) u + en 3 u * en (d+1) a)

private theorem cpos (d : ℕ) : 0 ≤ C d := by unfold C; positivity
private theorem w1 (k : Mode) : (1:ℝ) ≤ weight k := by
  unfold weight; linarith [Finset.sum_nonneg (fun (i : Fin 3) (_ : i∈Finset.univ) => abs_nonneg (k i : ℝ))]
private theorem gm (j : ℕ) (a : Mode → ℂ) (k : Mode) : 0 ≤ gain j a k := by
  exact mul_nonneg (pow_nonneg (weight_nonneg _) _) (norm_nonneg _)
private theorem low (a : Mode → ℂ) (ha : Summable (mass 3 a)) : Summable (mass 1 a) := by
  apply ha.of_nonneg_of_le (fun k => sq_nonneg _)
  intro k; unfold mass
  exact pow_le_pow_left₀ (gm _ _ _) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (w1 k) (by decide : 1≤3)) (norm_nonneg _)) 2

theorem absolute_term (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (n : Mode)
    (ha : Summable (mass 3 a)) (ham : Summable (mass (d+1) a))
    (hu : Summable (mass 3 u)) (hum : Summable (mass (d+1) u)) :
    Summable (term a u d j n) := by
  have inj : Function.Injective (fun h : Mode => n-h) := fun _ _ hh => sub_right_inj.mp hh
  have hs := (((ham.add ((low u hu).comp_injective inj)).add (low a ha)).add (hum.comp_injective inj)).mul_left (C d)
  apply Summable.of_norm_bounded _ hs
  intro h
  change ‖(symbol d j h (n-h) : ℂ)*a h*u (n-h)‖ ≤
    C d * ((gain (d+1) a h)^2 + (gain 1 u (n-h))^2 + (gain 1 a h)^2 + (gain (d+1) u (n-h))^2)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (symbol_tame d j h (n-h)) (norm_nonneg _)) (norm_nonneg _)
    _ = C d * (gain (d+1) a h * gain 1 u (n-h) + gain 1 a h * gain (d+1) u (n-h)) := by
      simp only [gain,pow_one]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (cpos d)
      nlinarith [sq_nonneg (gain (d+1) a h - gain 1 u (n-h)),
        sq_nonneg (gain 1 a h - gain (d+1) u (n-h)),sq_nonneg (gain (d+1) a h),
        sq_nonneg (gain 1 a h),sq_nonneg (gain 1 u (n-h)),sq_nonneg (gain (d+1) u (n-h))]

/-- For any finite observed band and coefficient band choose the input band
with every complementary frequency needed; its size never enters the bounds. -/
def inputs (o s : Finset Mode) := o.biUnion fun n => s.image (fun h => n-h)

theorem finite_coeff (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (o s : Finset Mode)
    {n : Mode} (hn : n ∈ o) :
    coeff (commutator s (inputs o s) o a u d j) n = ∑ h ∈ s, term a u d j n h := by
  classical
  rw [comm_symbol _ _ _ _ _ _ _ hn,output]
  apply Finset.sum_congr rfl; intro h hh
  have hi : n-h ∈ inputs o s :=
    Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image.mpr ⟨h,hh,rfl⟩⟩
  have eqn : ∀ k : Mode, h+k=n ↔ k=n-h := by intro k; rw [add_comm,eq_sub_iff_add_eq]
  simp_rw [eqn]
  simp [hi,term]

theorem finite_energy (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (o : Finset Mode)
    (ha : Summable (mass 3 a)) (ham : Summable (mass (d+1) a))
    (hu : Summable (mass 3 u)) (hum : Summable (mass (d+1) u)) :
    ∑ n ∈ o, ‖full a u d j n‖^2 ≤ rhs a u d := by
  classical
  have ev (j : ℕ) (a : Mode → ℂ) (h : Summable (mass j a)) (S : Finset Mode) :
      energy S j a ≤ en j a := h.sum_le_tsum _ (fun k _ => sq_nonneg _)
  have lm : 0 ≤ latticeMass := by
    change 0 ≤ ∑' k, 1/(weight k)^4
    exact tsum_nonneg fun k => by positivity
  have hlim : Tendsto (fun S : Finset Mode => ∑ n ∈ o, ‖∑ h ∈ S,term a u d j n h‖^2) atTop
      (𝓝 (∑ n ∈ o, ‖full a u d j n‖^2)) := by
    apply tendsto_finset_sum; intro n _
    exact (absolute_term _ _ _ _ _ ha ham hu hum).hasSum.norm.pow _
  apply le_of_tendsto' hlim
  intro S
  rw [Finset.sum_congr rfl (fun n (hn : n ∈ o) => congrArg (fun z : ℂ => ‖z‖^2) (finite_coeff a u d j o S hn).symm)]
  refine (periodic_sobolev_commutator _ _ _ _ _ _ _).trans ?_
  unfold rhs
  have pos (S : Finset Mode) (m : ℕ) (v : Mode → ℂ) : 0 ≤ energy S m v := Finset.sum_nonneg fun k _ => sq_nonneg _
  have ep (m : ℕ) (v : Mode → ℂ) : 0 ≤ en m v := tsum_nonneg fun k => sq_nonneg _
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (ev _ _ ha _) (ev _ _ hum _) (pos _ _ _) (ep _ _))
    (mul_le_mul (ev _ _ hu _) (ev _ _ ham _) (pos _ _ _) (ep _ _))) (by positivity)

/-- Absolute convergence at every frequency and a single all-frequency
Hᵐ/H³ bound with no cutoffs, for arbitrary data of the indicated orders. -/
theorem full_sobolev_commutator (a u : Mode → ℂ) (d : ℕ) (j : Fin 3)
    (ha : Summable (mass 3 a)) (ham : Summable (mass (d+1) a))
    (hu : Summable (mass 3 u)) (hum : Summable (mass (d+1) u)) :
    Summable (fun n => ‖full a u d j n‖^2) ∧ (∑' n, ‖full a u d j n‖^2) ≤ rhs a u d := by
  have h := fun (o : Finset Mode) => finite_energy a u d j o ha ham hu hum
  have sm := summable_of_sum_le (fun n => sq_nonneg ‖full a u d j n‖) h
  exact ⟨sm,le_of_tendsto' sm.hasSum h⟩

#print axioms full_sobolev_commutator
open MeasureTheory UnitAddTorus
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Parseval gives coefficient convolution for arbitrary continuous fields
without any hypothesis that either Fourier expansion converges uniformly. -/
theorem product_formula (A B : Field) (n : Mode) :
    HasSum (fun h => coeff A h * coeff B (n-h)) (coeff (A*B) n) := by
  let D : Field := mFourier n * star B
  have shift (h : Mode) : conj (coeff D h) = coeff B (n-h) := by
    unfold coeff mFourierCoeff; rw [←integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    change conj ((mFourier (-h) x) * (mFourier n x * conj (B x))) =
      mFourier (-(n-h)) x * B x
    rw [map_mul,map_mul,Complex.conj_conj,←mFourier_neg,←mFourier_neg,neg_neg,←mul_assoc,←mFourier_add]
    rw [show h + -n = -(n-h) by abel]
  have parse := hasSum_prod_mFourierCoeff (d:=Fin 3) (D.toLp 2 volume ℂ) (A.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at parse
  have it : (∫ x, conj ((D.toLp 2 volume ℂ) x) * ((A.toLp 2 volume ℂ) x)) = coeff (A*B) n := by
    unfold coeff mFourierCoeff
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume D,
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume A] with x hd ha
    rw [hd,ha]
    change conj (mFourier n x * conj (B x)) * A x = mFourier (-n) x * (A x * B x)
    rw [map_mul,Complex.conj_conj,←mFourier_neg]; ring
  rw [it] at parse
  apply parse.congr_fun; intro h
  symm
  change conj (coeff D h)* coeff A h = _
  rw [shift,mul_comm]

/-- Physical multiplication inside both terms of the full commutator.
D and V represent the normalized derivative of U and its order-(d+1)
Fourier multiplier; only their precise multiplier identities are needed. -/
theorem actual_comm (A U D V : Field) (d : ℕ) (j : Fin 3) (n : Mode)
    (hd : ∀ k, coeff D k = (k j : ℂ)*coeff U k)
    (hv : ∀ k, coeff V k = (weight k^(d+1):ℝ) * ((k j:ℂ)*coeff U k)) :
    full (coeff A) (coeff U) d j n =
      (weight n^(d+1):ℝ)*coeff (A*D) n - coeff (A*V) n := by
  have h := ((product_formula A D n).mul_left ((weight n^(d+1):ℝ):ℂ)).sub (product_formula A V n)
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro k
  symm
  change ((weight n^(d+1):ℝ):ℂ)*(coeff A k * coeff D (n-k))-coeff A k * coeff V (n-k) = _
  rw [hd,hv]; unfold term symbol
  rw [show k+(n-k)=n by abel]
  push_cast; ring

theorem physical_sobolev_commutator (A U D V : Field) (d : ℕ) (j : Fin 3)
    (hd : ∀ k, coeff D k = (k j : ℂ)*coeff U k)
    (hv : ∀ k, coeff V k = (weight k^(d+1):ℝ) * ((k j:ℂ)*coeff U k))
    (ha : Summable (mass 3 (coeff A))) (ham : Summable (mass (d+1) (coeff A)))
    (hu : Summable (mass 3 (coeff U))) (hum : Summable (mass (d+1) (coeff U))) :
    let z := fun n => (weight n^(d+1):ℝ)*coeff (A*D) n - coeff (A*V) n
    Summable (fun n => ‖z n‖^2) ∧ (∑' n, ‖z n‖^2) ≤ rhs (coeff A) (coeff U) d := by
  simpa only [actual_comm A U D V d j _ hd hv] using
    full_sobolev_commutator (coeff A) (coeff U) d j ha ham hu hum

#print axioms physical_sobolev_commutator
end
end Schlafli.PeriodicTameLimit



