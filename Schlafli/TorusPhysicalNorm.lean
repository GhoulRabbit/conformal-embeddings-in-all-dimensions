import Schlafli.PhysicalMixedEnergy

namespace Schlafli.TorusPhysicalNorm
open NewtonFourierTail NewtonTorusSmoothing PeriodicTameCommutator PeriodicTameLimit MixedDerivativeCommutator PhysicalMixedEnergy
open MeasureTheory UnitAddTorus
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem pure_poly (m : ℕ) (j : Fin 3) (k : Mode) : poly (List.replicate m j) k = (k j:ℝ)^m := by
  induction m with
  | zero => simp [poly]
  | succ m ih => simp [List.replicate_succ,poly,ih,pow_succ']

def integralSq (f : Field) := ∫ x : Torus, ‖f x‖^2
def grade (m : ℕ) (f : Field) (diffs : Fin 3 → Field) :=
  (4:ℝ)^(2*m) * (integralSq f + ∑ j, integralSq (diffs j))

private theorem power_pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (x+y)^p ≤ (2:ℝ)^p * (x^p + y^p) := by
  have e : x+y ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
  refine (pow_le_pow_left₀ (add_nonneg hx hy) e p).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; linarith [pow_nonneg hx p]
  · rw [max_eq_left h]; linarith [pow_nonneg hy p]

private theorem wbound (p : ℕ) (k : Mode) :
    weight k ^ p ≤ (4:ℝ)^p * (1+∑ j, |(k j:ℝ)|^p) := by
  let a := |(k 0:ℝ)|
  let b := |(k 1:ℝ)|
  let c := |(k 2:ℝ)|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hw : weight k = (1+a)+(b+c) := by simp [weight,a,b,c,Fin.sum_univ_three]; ring
  have h4 : (4:ℝ)^p = (2:ℝ)^p*(2:ℝ)^p := by rw [←mul_pow]; norm_num
  rw [hw,h4]
  refine (power_pair _ _ (by positivity) (by positivity) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (power_pair _ _ zero_le_one ha p) (power_pair _ _ hb hc p)) (by positivity)).trans (le_of_eq ?_)
  simp [Fin.sum_univ_three,a,b,c]; ring

private theorem squared (f : Field) : HasSum (fun k => ‖coeff f k‖^2) (integralSq f) := by
  have h := hasSum_sq_mFourierCoeff (d:=Fin 3) (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  have he : (∫ x : Torus, ‖(f.toLp 2 volume ℂ) x‖^2) = integralSq f := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume f] with x hx
    rw [hx]
  rw [he] at h; exact h

/-- Continuous pure coordinate derivatives of order m imply the actual
Fourier Sobolev summability and its bound by physical-space L² integrals. -/
theorem sobolev_of_pure (m : ℕ) (f : Field) (D : Fin 3 → Field)
    (hd : ∀ j, Iterated (List.replicate m j) f (D j)) :
    Summable (mass m (coeff f)) ∧ en m (coeff f) ≤ grade m f D := by
  have pureNorm (k : Mode) (j : Fin 3) :
      ‖coeff (D j) k‖^2 = |(k j:ℝ)|^(2*m)*‖coeff f k‖^2 := by
    rw [iterated_coeff (hd j),pure_poly,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,mul_pow,←pow_mul,Nat.mul_comm m 2]
  have bound (k : Mode) : mass m (coeff f) k ≤ (4:ℝ)^(2*m) * (‖coeff f k‖^2 + ∑ j, ‖coeff (D j) k‖^2) := by
    simp only [mass,mul_pow,←pow_mul,Nat.mul_comm m 2,pureNorm]
    refine (mul_le_mul_of_nonneg_right (wbound (2*m) k) (sq_nonneg _)).trans (le_of_eq ?_)
    rw [←Finset.sum_mul]; ring
  have hs : HasSum (fun k => (4:ℝ)^(2*m) * (‖coeff f k‖^2 + ∑ j, ‖coeff (D j) k‖^2)) (grade m f D) :=
    ((squared f).add (hasSum_sum fun j (_ : j∈(Finset.univ : Finset (Fin 3))) => squared (D j))).mul_left _
  have sm := hs.summable.of_nonneg_of_le (fun k => sq_nonneg _) bound
  exact ⟨sm,(sm.tsum_le_tsum bound hs.summable).trans_eq hs.tsum_eq⟩

/-- Entire integer-order mixed commutator for periodic scalar fields, stated
using only physical coordinate derivatives and physical L² integrals. -/
theorem local_integral_bound {A U D V Z : Field} {i j : Fin 3} {α : List (Fin 3)}
    (hd : Partial j U D) (hv : Iterated (i::α) D V) (hz : Iterated (i::α) (A*D) Z)
    (A3 Am U3 Um : Fin 3 → Field)
    (a3 : ∀ k, Iterated (List.replicate 3 k) A (A3 k))
    (am : ∀ k, Iterated (List.replicate (α.length+1) k) A (Am k))
    (u3 : ∀ k, Iterated (List.replicate 3 k) U (U3 k))
    (um : ∀ k, Iterated (List.replicate (α.length+1) k) U (Um k)) :
    (∫ x : Torus, ‖Z x - A x * V x‖^2) ≤ 2*(C α.length)^2*latticeMass *
       (grade 3 A A3*grade (α.length+1) U Um + grade 3 U U3*grade (α.length+1) A Am) := by
  have a := sobolev_of_pure _ _ _ a3
  have b := sobolev_of_pure _ _ _ am
  have c := sobolev_of_pure _ _ _ u3
  have d := sobolev_of_pure _ _ _ um
  have nn (k : ℕ) (F : Field) : 0 ≤ en k (coeff F) := tsum_nonneg fun _ => sq_nonneg _
  have lm : 0 ≤ latticeMass := by
    change 0 ≤ ∑' k, 1/(weight k)^4; exact tsum_nonneg fun k => by positivity
  refine (integral_mixed hd hv hz a.1 b.1 c.1 d.1).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul a.2 d.2 (nn _ _) ((nn _ _).trans a.2))
    (mul_le_mul c.2 b.2 (nn _ _) ((nn _ _).trans c.2))) (by positivity)

#print axioms sobolev_of_pure
#print axioms local_integral_bound
end
end Schlafli.TorusPhysicalNorm
