import Schlafli.NewtonTorusSmoothing
import Mathlib.Algebra.Order.Ring.Abs

namespace Schlafli.PeriodicTameCommutator
open NewtonFourierTail NewtonTorusSmoothing UnitAddTorus MeasureTheory
open scoped BigOperators
noncomputable section

private theorem comp_weight (k : Mode) (i : Fin 3) : |(k i : ℝ)| ≤ weight k := by
  unfold weight
  linarith [Finset.single_le_sum (fun (j : Fin 3) _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i)]

private theorem weight_add (k l : Mode) : weight (k+l) ≤ weight k + weight l := by
  unfold weight
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 3) _ => abs_add_le (k i : ℝ) (l i : ℝ))
  simp only [Finset.sum_add_distrib] at h
  simp only [Pi.add_apply,Int.cast_add]
  linarith

private theorem weight_lip (k l : Mode) : |weight (k+l)-weight l| ≤ weight k := by
  apply abs_le.mpr
  have h := weight_add (-k) (k+l)
  have e : weight (-k)=weight k := by simp [weight]
  rw [e,neg_add_cancel_left] at h
  constructor <;> linarith [weight_add k l]

def C (d : ℕ) : ℝ := (d+1 : ℕ) * 2^d

/-- Symbol of the actual commutator of the multiplier of order d+1 with
multiplication followed by the derivative normalized by 2πi. -/
def symbol (d : ℕ) (j : Fin 3) (h k : Mode) : ℝ :=
  (weight (h+k)^(d+1)-weight k^(d+1)) * (k j : ℝ)

theorem symbol_tame (d : ℕ) (j : Fin 3) (h k : Mode) :
    |symbol d j h k| ≤ C d * (weight h^(d+1)*weight k + weight h*weight k^(d+1)) := by
  have hp := abs_pow_sub_pow_le (weight (h+k)) (weight k) (d+1)
  simp only [Nat.add_sub_cancel,abs_of_nonneg (weight_nonneg _)] at hp
  have hb : max (weight (h+k)) (weight k) ≤ 2 * max (weight h) (weight k) := by
    apply max_le
    · linarith [weight_add h k,le_max_left (weight h) (weight k),le_max_right (weight h) (weight k)]
    · linarith [weight_nonneg h, le_max_left (weight h) (weight k),le_max_right (weight h) (weight k)]
  have hh := weight_nonneg h
  have hk := weight_nonneg k
  have hx : max (weight h) (weight k)^d ≤ weight h^d + weight k^d := by
    rcases le_total (weight h) (weight k) with hz|hz
    · rw [max_eq_right hz]; linarith [pow_nonneg hh d]
    · rw [max_eq_left hz]; linarith [pow_nonneg hk d]
  rw [symbol,abs_mul]
  calc
    _ ≤ (weight h * (d+1:ℕ) * (2 * max (weight h) (weight k))^d) * weight k := by
      apply mul_le_mul _ (comp_weight k j) (abs_nonneg _) (by positivity)
      apply hp.trans
      gcongr
      · exact weight_lip h k

    _ ≤ (weight h * (d+1:ℕ) * (2^d * (weight h^d + weight k^d))) * weight k := by
      rw [mul_pow]; gcongr
    _ = _ := by unfold C; rw [pow_succ,pow_succ]; ring

def conv (s t : Finset Mode) (a u : Mode → ℝ) (n : Mode) : ℝ :=
  ∑ h ∈ s, ∑ k ∈ t, if h+k=n then a h * u k else 0

private theorem conv_flip (s t : Finset Mode) (a u : Mode → ℝ) (n : Mode) :
    conv s t a u n = conv t s u a n := by
  unfold conv; rw [Finset.sum_comm]; simp_rw [add_comm,mul_comm]

private theorem conv_row (s t : Finset Mode) (a u : Mode → ℝ) (n : Mode) :
    conv s t a u n = ∑ h ∈ s, a h * (if n-h ∈ t then u (n-h) else 0) := by
  unfold conv
  apply Finset.sum_congr rfl; intro h _
  simp_rw [show ∀ k : Mode, h+k=n ↔ k=n-h by intro k; rw [add_comm,eq_sub_iff_add_eq]]
  simp

private theorem row_mass (s : Finset Mode) (a u : Mode → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ s, a i * u i)^2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * (u i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (a i)*u i)
  simpa only [←mul_assoc,Real.mul_self_sqrt (ha _),mul_pow,Real.sq_sqrt (ha _)] using h

theorem finite_young (s t o : Finset Mode) (a u : Mode → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ n ∈ o, (conv s t a u n)^2 ≤ (∑ h ∈ s, a h)^2 * ∑ k ∈ t, (u k)^2 := by
  classical
  have col (h : Mode) : ∑ n ∈ o, (if n-h ∈ t then u (n-h) else 0)^2 ≤ ∑ k ∈ t, (u k)^2 := by
    let sub := o.filter (fun n => n-h ∈ t)
    have hi : Set.InjOn (fun n : Mode => n-h) (↑sub : Set Mode) := (fun _ _ _ _ he => sub_left_inj.mp he)
    have inc : sub.image (fun n => n-h) ⊆ t := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨n,hn,rfl⟩; exact (Finset.mem_filter.mp hn).2
    have hh := Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => sq_nonneg (u i))
    rw [Finset.sum_image hi] at hh
    simpa [sub,Finset.sum_filter,ite_pow] using hh
  let m := ∑ h ∈ s, a h
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => ha i
  calc
    _ ≤ ∑ n ∈ o, m * ∑ h ∈ s, a h * (if n-h ∈ t then u (n-h) else 0)^2 := by
      apply Finset.sum_le_sum; intro n _; rw [conv_row]; exact row_mass _ _ _ ha
    _ = m * ∑ h ∈ s, a h * ∑ n ∈ o, (if n-h ∈ t then u (n-h) else 0)^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ m * ∑ h ∈ s, a h * ∑ k ∈ t, (u k)^2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (col h) (ha h))) hm
    _ = _ := by rw [←Finset.sum_mul,pow_two]; dsimp [m]; ring

def gain (m : ℕ) (a : Mode → ℂ) (h : Mode) : ℝ := weight h ^ m * ‖a h‖
def output (s t : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (n : Mode) : ℂ :=
  ∑ h ∈ s, ∑ k ∈ t, if h+k=n then (symbol d j h k : ℂ)*a h*u k else 0

private theorem gain_nn (d : ℕ) (a : Mode → ℂ) (h : Mode) : 0 ≤ gain d a h :=
  mul_nonneg (pow_nonneg (weight_nonneg _) _) (norm_nonneg _)

def lowhigh (s t : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (n : Mode) : ℝ :=
  conv s t (gain 1 a) (gain (d+1) u) n
theorem output_bound (s t : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) (n : Mode) :
    ‖output s t a u d j n‖ ≤ C d * (lowhigh s t a u d n + lowhigh t s u a d n) := by
  classical
  unfold lowhigh
  rw [conv_flip t s]
  unfold output conv
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_zero,add_zero,mul_zero,le_refl]
  unfold gain
  simp only [pow_one]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (symbol_tame d j h k) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

def part (s t : Finset Mode) (a u : Mode → ℂ) (d : ℕ) :=
  (∑ h ∈ s, gain 1 a h)^2 * ∑ k ∈ t, (gain (d+1) u k)^2

private theorem lowhigh_nn (s t : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (n : Mode) :
    0 ≤ lowhigh s t a u d n := by
  unfold lowhigh conv; exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun k _ => by split_ifs <;> first | exact mul_nonneg (gain_nn _ _ _) (gain_nn _ _ _) | exact le_rfl

theorem squared_estimate (s t o : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) :
    ∑ n ∈ o, ‖output s t a u d j n‖^2 ≤
      2*(C d)^2*(part s t a u d + part t s u a d) := by
  have hc : 0 ≤ C d := by unfold C; positivity
  have step (n : Mode) : ‖output s t a u d j n‖^2 ≤
      2*(C d)^2 * ((lowhigh s t a u d n)^2+(lowhigh t s u a d n)^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (output_bound s t a u d j n) 2
    rw [mul_pow] at h
    nlinarith [mul_nonneg (sq_nonneg (C d)) (sq_nonneg (lowhigh s t a u d n-lowhigh t s u a d n))]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun n (_ : n ∈ o) => step n)
    _ = 2*(C d)^2 * ((∑ n ∈ o,(lowhigh s t a u d n)^2)+(∑ n ∈ o,(lowhigh t s u a d n)^2)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (finite_young s t o _ _ (gain_nn 1 a))
      (finite_young t s o _ _ (gain_nn 1 u))) (by positivity)
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def analyze := (mFourierBasis (d:=Fin 3)).repr.toLinearEquiv.toLinearMap.comp
  (ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure Torus) ℂ).toLinearMap

private theorem ac (f : Field) (n : Mode) : analyze f n = coeff f n := by
  change mFourierBasis.repr (ContinuousMap.toLp (E:=ℂ) 2 volume ℂ f) n = _
  rw [mFourierBasis_repr,mFourierCoeff_toLp]; rfl

private theorem plane (n : Mode) :
    analyze (mFourier n) = lp.single 2 n (1:ℂ) := by
  change mFourierBasis.repr (mFourierLp 2 n) = _
  rw [show mFourierLp 2 n = mFourierBasis n by simp only [coe_mFourierBasis],HilbertBasis.repr_self]

def synth (s : Finset Mode) (a : Mode → ℂ) : Field := ∑ k ∈ s, a k • mFourier k

theorem coeff_synth (s : Finset Mode) (a : Mode → ℂ) (n : Mode) :
    coeff (synth s a) n = if n∈s then a n else 0 := by
  classical
  rw [←ac]
  simp only [synth,map_sum,map_smul,plane,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,lp.single_apply]
  simp [Pi.single_apply,mul_ite]

private theorem pair_poly (s t : Finset Mode) (a u : Mode → ℂ) :
    synth s a * synth t u = ∑ h ∈ s, ∑ k ∈ t, (a h*u k) • mFourier (h+k) := by
  ext x
  simp [synth,Finset.sum_mul,Finset.mul_sum,mFourier_add,mul_mul_mul_comm,mul_assoc,mul_left_comm,mul_comm]
  rw [Finset.sum_comm]; simp_rw [mul_comm ((mFourier _) x) ((mFourier _) x)]

theorem coeff_product (s t : Finset Mode) (a u : Mode → ℂ) (n : Mode) :
    coeff (synth s a * synth t u) n =
      ∑ h ∈ s, ∑ k ∈ t, if h+k=n then a h*u k else 0 := by
  rw [pair_poly,←ac]
  simp only [map_sum,map_smul,plane,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,lp.single_apply]
  simp [Pi.single_apply,mul_ite,eq_comm]

/-- Cutoff multiplier on actual continuous torus fields. -/
def Lambda (o : Finset Mode) (m : ℕ) (f : Field) : Field :=
  synth o (fun n => (weight n^m : ℝ) * coeff f n)

/-- Unit-normalized coordinate derivative on a finite Fourier polynomial. -/
def diffpoly (t : Finset Mode) (u : Mode → ℂ) (j : Fin 3) : Field :=
  synth t (fun k => (k j : ℂ) * u k)

def commutator (s t o : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) : Field :=
  Lambda o (d+1) (synth s a * diffpoly t u j) -
    synth s a * diffpoly t (fun k => (weight k ^(d+1) : ℝ) * u k) j

theorem comm_symbol (s t o : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3)
    {n : Mode} (hn : n∈o) : coeff (commutator s t o a u d j) n = output s t a u d j n := by
  rw [←ac,commutator,map_sub]
  change analyze _ n - analyze _ n = _
  rw [ac,ac,Lambda,coeff_synth,if_pos hn]
  simp only [diffpoly,coeff_product,output,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : h+k=n
  · subst n; simp only [if_true,symbol,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_intCast]; ring
  · simp [he]

/-- The estimates are uniform over independent input and output truncations. -/
theorem periodic_low_high (s t o : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) :
    ∑ n ∈ o, ‖coeff (commutator s t o a u d j) n‖^2 ≤
      2*(C d)^2*(part s t a u d + part t s u a d) := by

  simpa only [← Finset.sum_congr rfl (fun n (hn : n∈o) => congrArg (fun z : ℂ => ‖z‖^2)
    (comm_symbol s t o a u d j hn))] using squared_estimate s t o a u d j

#print axioms periodic_low_high
private theorem weight_pos (k : Mode) : 0 < weight k := by unfold weight; positivity
private def decay (k : Mode) : ℝ := 1 / (weight k)^4
private theorem decay_pos (k : Mode) : 0 < decay k := by
  unfold decay; have := weight_pos k; positivity

/-- The dimension-three borderline needed here is 4>3. Dominate the kernel
by the product of three one-dimensional p-series of exponent 4/3. -/
theorem decay_summable : Summable decay := by
  let z (j : ℤ) := 1 / |(j:ℝ)+1/2|^(4/3:ℝ)
  have sz : Summable z := (Real.summable_one_div_int_add_rpow (1/2) (4/3)).2 (by norm_num)
  have zp (k : ℤ) : 0 ≤ z k := by dsimp [z]; positivity
  have st := sz.mul_of_nonneg (sz.mul_of_nonneg sz zp zp) zp (fun a => mul_nonneg (zp a.1) (zp a.2))
  let idx (k : Mode) : ℤ × (ℤ × ℤ) := (k 0,k 1,k 2)
  have inj : Function.Injective idx := by
    intro k l h; ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun a : ℤ × ℤ × ℤ => a.2.1) h
    · exact congrArg (fun a : ℤ × ℤ × ℤ => a.2.2) h
  refine (st.comp_injective inj).of_nonneg_of_le (fun k => (decay_pos k).le) ?_
  intro k
  let p := (4/3:ℝ)
  have shift (j : ℤ) : 0 < |(j:ℝ)+1/2| := by
    rw [abs_pos]; rcases le_or_gt 0 j with hj|hj
    · have h : (0:ℝ) ≤ j := by exact_mod_cast hj
      exact ne_of_gt (by linarith)
    · have h : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      exact ne_of_lt (by linarith)
  have less (i : Fin 3) : |(k i:ℝ)+1/2|^p ≤ (weight k)^p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num [p])
    have hh := Finset.single_le_sum (fun (j : Fin 3) _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i)
    unfold weight
    calc
      _ ≤ |(k i:ℝ)|+|(1/2:ℝ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; linarith
  change 1/(weight k)^4 ≤ (1 / |(k 0:ℝ)+1/2|^p) * (1 / |(k 1:ℝ)+1/2|^p * (1 / |(k 2:ℝ)+1/2|^p))
  rw [one_div_mul_one_div,one_div_mul_one_div]
  apply one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos (shift _) _) (mul_pos (Real.rpow_pos_of_pos (shift _) _) (Real.rpow_pos_of_pos (shift _) _)))
  have wp : 0 < weight k := weight_pos k
  calc
    _ ≤ (weight k)^p * ((weight k)^p * (weight k)^p) :=
      mul_le_mul (less 0) (mul_le_mul (less 1) (less 2) (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [←Real.rpow_add (weight_pos k),←Real.rpow_add (weight_pos k)]
                rw [show p+(p+p)=(4:ℝ) by norm_num [p]]; exact Real.rpow_natCast _ 4

def latticeMass := ∑' k : Mode, decay k

def energy (s : Finset Mode) (m : ℕ) (a : Mode → ℂ) : ℝ := ∑ k ∈ s,(gain m a k)^2

theorem low_by_three (s : Finset Mode) (a : Mode → ℂ) :
    (∑ k ∈ s, gain 1 a k)^2 ≤ latticeMass * energy s 3 a := by
  have iden (k : Mode) : gain 1 a k = (1/weight k^2)*gain 3 a k := by
    have p := (weight_pos k).ne'; simp only [gain,pow_one]; field_simp; ring
  simp_rw [iden]
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => 1/weight k^2) (gain 3 a)
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have e (k : Mode) : (1/weight k^2)^2 = decay k := by unfold decay; ring
  simp_rw [e]
  exact decay_summable.sum_le_tsum s (fun k _ => (decay_pos k).le)

/-- Full finite Galerkin H³ × Hᵐ tame commutator inequality on the actual
three-torus with a constant independent of all three frequency cutoffs. -/
theorem periodic_sobolev_commutator (s t o : Finset Mode) (a u : Mode → ℂ) (d : ℕ) (j : Fin 3) :
    ∑ n ∈ o, ‖coeff (commutator s t o a u d j) n‖^2 ≤
      2*(C d)^2*latticeMass * (energy s 3 a*energy t (d+1) u + energy t 3 u*energy s (d+1) a) := by
  have bound (s t : Finset Mode) (a u : Mode → ℂ) :
      part s t a u d ≤ latticeMass * energy s 3 a * energy t (d+1) u :=
    mul_le_mul_of_nonneg_right (low_by_three s a) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  calc
    _ ≤ _ := periodic_low_high s t o a u d j
    _ ≤ 2*(C d)^2*(_+_) := mul_le_mul_of_nonneg_left (add_le_add (bound s t a u) (bound t s u a)) (by positivity)
    _ = _ := by ring

#print axioms periodic_sobolev_commutator
end
end Schlafli.PeriodicTameCommutator






