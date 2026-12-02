import Schlafli.ConcreteNewtonStage
import Schlafli.PeriodicTameCommutator

namespace Schlafli.ConcreteNewtonStage
open NewtonFourierTail NewtonTorusSmoothing NewtonPhysicalBounds UnitAddTorus MeasureTheory
open scoped BigOperators
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def analysis := (mFourierBasis (d:=Fin 3)).repr.toLinearEquiv.toLinearMap.comp
  (ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure Torus) ℂ).toLinearMap
private theorem ac (f : Field) (n : Mode) : analysis f n = coeff f n := by
  change mFourierBasis.repr (ContinuousMap.toLp (E:=ℂ) 2 volume ℂ f) n = _
  rw [mFourierBasis_repr,mFourierCoeff_toLp]; rfl

def banded (T : ℝ) (f : Field) : Prop := ∀ k, T < weight k → coeff f k = 0

/-- Actual partial sum on the torus, one physical scalar component. -/
def ambient (θ : ℕ → ℝ) (v : ℕ → Field) (n : ℕ) : Field := ∑ i ∈ Finset.range n, smooth (θ i) (v i)

theorem ambient_pullback (θ : ℕ → ℝ) (v : ℕ → Field) (n : ℕ) (x : P) :
    (ambient θ v n (descend x)).re = ∑ i ∈ Finset.range n, realLift (θ i) (v i) x := by
  simp [ambient,ContinuousMap.sum_apply,realLift,Function.comp_def,lift]

theorem ambient_banded {θ : ℕ → ℝ} (mono : Monotone θ) (v : ℕ → Field) (n : ℕ) :
    banded (θ n) (ambient θ v (n+1)) := by
  intro k hk
  rw [← ac,ambient,map_sum,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [ac,coeff_smooth,low,if_neg]
  exact not_le.mpr ((mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_lt hk)

theorem ambient_within (θ : ℕ → ℝ) (v : ℕ → Field) (n : ℕ) (x : ℝ)
    (le : ∀ i, i < n → θ i ≤ x) : banded x (ambient θ v n) := by
  intro k hk
  rw [← ac,ambient,map_sum,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [ac,coeff_smooth,low,if_neg]
  exact not_le.mpr ((le i (Finset.mem_range.mp hi)).trans_lt hk)

theorem banded_projection {T : ℝ} {f : Field} (hf : banded T f) :
    coeff (smooth T f) = coeff f := by
  rw [coeff_smooth]
  funext k
  by_cases h : weight k ≤ T
  · simp [low,h]
  · simp [low,h,hf k (lt_of_not_ge h)]

theorem band_gain {T : ℝ} (ht : 0 ≤ T) {f : Field} (hf : banded T f)
    (j k : ℕ) (h : Summable (mass j (coeff f))) :
    Summable (mass (j+k) (coeff f)) ∧ normAt (j+k) f ≤ T^k * normAt j f := by
  have eq : low T (coeff f) = coeff f := (coeff_smooth T f).symm.trans (banded_projection hf)
  simpa only [normAt,eq] using (low_gain T ht j k (coeff f) h)

/-- A fixed loss of any size is absorbed by increasing the differentiability
order. In particular constants from products in physical coordinates may
cost a few extra powers without changing the rapid decay conclusion. -/
theorem adjacent_general {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) (adj : t^2=x^3)
    (loss l m : ℕ) (hl : 3*m+2*loss ≤ l) : x^(l+loss)/t^l ≤ 1/t^m := by
  have hp : 0 < t := by linarith
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),one_mul]
  apply (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hx _) (pow_nonneg hp.le _))
    (pow_nonneg hp.le _) (by decide : 3 ≠ 0)).mp
  calc
    (x^(l+loss)*t^m)^3 = (x^3)^(l+loss)*t^(m*3) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (l+loss) 3]
    _ = t^(2*(l+loss)+m*3) := by rw [← adj,← pow_mul,← pow_add]
    _ ≤ t^(l*3) := pow_le_pow_right₀ ht (by omega)
    _ = _ := pow_mul t l 3

theorem single_tail {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) (adj : t^2=x^3)
    (j loss l m : ℕ) (hl : 3*m+2*loss ≤ l) (f : Field) {C : ℝ} (hc : 0 ≤ C)
    (high : Summable (mass (j+l) (coeff f))) (growth : normAt (j+l) f ≤ C*x^(l+loss)) :
    normAt j (f-smooth t f) ≤ C/t^m := by
  have tp : 0 < t := by linarith
  unfold normAt
  rw [coeff_tail]
  calc
    _ ≤ (t^l)⁻¹*normAt (j+l) f := (high_decay t tp j l _ high).2
    _ ≤ (t^l)⁻¹*(C*x^(l+loss)) := mul_le_mul_of_nonneg_left growth (by positivity)
    _ = C*(x^(l+loss)/t^l) := by ring
    _ ≤ C*(1/t^m) := mul_le_mul_of_nonneg_left (adjacent_general hx ht adj loss l m hl) hc
    _ = _ := by ring

/-- In (L) j=b+1+l; the derivative cost of the residual and the background
are accounted for separately. Every bound on the right comes from a norm
on the preceding iterate, and the constant is independent of its index. -/
theorem tail_from_tame {ι : Type*} (t x : ι → ℝ) (v : ι → Field)
    (b loss l m : ℕ) (hl : 3*m+2*loss ≤ l)
    (ht : ∀ i, 1 ≤ t i) (hx : ∀ i, 1 ≤ x i) (adj : ∀ i, (t i)^2=(x i)^3)
    (regular : ∀ i, Summable (mass (b+1+l) (coeff (v i))))
    (E Z e : ι → ℝ) (C CE CZ C0 : ℝ) (hc : 0 ≤ C) (hce : 0 ≤ CE) (hcz : 0 ≤ CZ) (hc0 : 0 ≤ C0)
    (tame : ∀ i, normAt (b+1+l) (v i) ≤ C*(E i+(1+Z i)*e i))
    (err : ∀ i, E i ≤ CE*(x i)^(l+loss)) (back : ∀ i, Z i ≤ CZ*(x i)^(l+loss))
    (base : ∀ i, 0 ≤ e i ∧ e i ≤ C0) :
    ∀ i, normAt (b+1) (v i - smooth (t i) (v i)) ≤ C*(CE+(1+CZ)*C0)/(t i)^m := by
  intro i
  have hp : 1 ≤ (x i)^(l+loss) := one_le_pow₀ (hx i)
  apply single_tail (le_trans zero_le_one (hx i)) (ht i) (adj i) (b+1) loss l m hl (v i)
    (by positivity) (regular i)
  have zg : 1+Z i ≤ (1+CZ)*(x i)^(l+loss) := by linarith [back i]
  have zpos : 0 ≤ (1+CZ)*(x i)^(l+loss) := by positivity
  have prod := mul_le_mul zg (base i).2 (base i).1 zpos
  refine (tame i).trans ((mul_le_mul_of_nonneg_left (add_le_add (err i) prod) hc).trans_eq ?_)
  ring

theorem banded_fixed {T : ℝ} {f : Field} (hf : banded T f) : smooth T f = f := by
  have off (k : Mode) (hk : k ∉ modes T) : coeff f k = 0 :=
    hf k (lt_of_not_ge fun h => hk ((mem_modes k T).mpr h))
  have hsum := hasSum_mFourier_series_of_summable
    (d:=Fin 3) (f:=f) (show Summable (coeff f) from summable_of_ne_finset_zero off)
  unfold smooth
  apply HasSum.unique _ hsum
  apply hasSum_sum_of_ne_finset_zero
  intro k hk; rw [show mFourierCoeff f k = 0 from off k hk,zero_smul]

theorem ambient_reproject {θ : ℕ → ℝ} (mono : Monotone θ) (v : ℕ → Field) (n : ℕ) :
    (fun x => (ambient θ v (n+1) (descend x)).re) =
    realLift (θ n) (ambient θ v (n+1)) := by
  funext x
  change _ = (smooth (θ n) _ (descend x)).re
  rw [banded_fixed (ambient_banded mono v n)]

#print axioms banded_fixed
#print axioms ambient_pullback
#print axioms ambient_banded
#print axioms tail_from_tame
end
end Schlafli.ConcreteNewtonStage



