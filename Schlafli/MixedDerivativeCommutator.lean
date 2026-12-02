import Schlafli.PeriodicTameLimit

namespace Schlafli.MixedDerivativeCommutator
open NewtonFourierTail NewtonTorusSmoothing PeriodicTameCommutator PeriodicTameLimit
open Filter
open scoped Topology
noncomputable section

def poly : List (Fin 3) → Mode → ℝ
  | [], _ => 1
  | i::α, k => (k i : ℝ)*poly α k

private theorem component (k : Mode) (j : Fin 3) : |(k j : ℝ)| ≤ weight k := by
  unfold weight
  linarith [Finset.single_le_sum (fun (i : Fin 3) _ => abs_nonneg (k i : ℝ)) (Finset.mem_univ j)]

private def radius (h k : Mode) := weight h + weight k
private theorem pos (h k : Mode) : 0 ≤ radius h k := add_nonneg (weight_nonneg h) (weight_nonneg k)
private theorem current (h k : Mode) (i : Fin 3) : |((h+k) i : ℝ)| ≤ radius h k := by
  simp only [Pi.add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (component _ _) (component _ _))
private theorem old (h k : Mode) (i : Fin 3) : |(k i : ℝ)| ≤ radius h k :=
  (component _ _).trans (le_add_of_nonneg_left (weight_nonneg _))
private theorem pbound (α : List (Fin 3)) (h k : Mode) : |poly α (h+k)| ≤ (radius h k)^α.length := by
  induction α with
  | nil => simp [poly]
  | cons i α ih =>
    simp only [poly,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (current _ _ _) ih (abs_nonneg _) (pos _ _)

private theorem diffstep (α : List (Fin 3)) (i : Fin 3) (h k : Mode) :
    |poly (i::α) (h+k) - poly (i::α) k| ≤ weight h * radius h k ^ α.length +
        |poly α (h+k)-poly α k| * radius h k := by
  simp only [poly,Pi.add_apply,Int.cast_add]
  rw [show ((h i:ℝ) + k i)*poly α (h+k)-(k i:ℝ)*poly α k =
    (h i:ℝ)*poly α (h+k) + (poly α (h+k)-poly α k)*(k i:ℝ) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul (component _ _) (pbound _ _ _) (abs_nonneg _) (weight_nonneg _))
    (mul_le_mul_of_nonneg_left (old _ _ _) (abs_nonneg _))

private theorem diff_radius (α : List (Fin 3)) (h k : Mode) :
    |poly α (h+k)-poly α k| * radius h k ≤ (α.length:ℝ)*weight h*radius h k ^ α.length := by
  induction α with
  | nil => simp [poly]
  | cons i α ih =>
    have he := add_le_add_left ih (weight h * radius h k ^ α.length)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right ((diffstep α i h k).trans he) (pos h k)
      _ = _ := by simp [pow_succ]; ring

theorem mixed_symbol (i : Fin 3) (α : List (Fin 3)) (j : Fin 3) (h k : Mode) :
    |(poly (i::α) (h+k) - poly (i::α) k)*(k j : ℝ)| ≤
      C α.length * (weight h^(α.length+1)*weight k + weight h*weight k^(α.length+1)) := by
  let m := α.length
  have wh := weight_nonneg h
  have wk := weight_nonneg k
  have hr : radius h k ≤ 2*max (weight h) (weight k) := by
    unfold radius; linarith [le_max_left (weight h) (weight k),le_max_right (weight h) (weight k)]
  have hx : max (weight h) (weight k)^m ≤ weight h^m + weight k^m := by
    rcases le_total (weight h) (weight k) with hz|hz
    · rw [max_eq_right hz]; linarith [pow_nonneg wh m]
    · rw [max_eq_left hz]; linarith [pow_nonneg wk m]
  have he : |poly (i::α) (h+k) - poly (i::α) k| ≤ ((m:ℝ)+1)*weight h * radius h k^m := by
    refine (diffstep α i h k).trans ((add_le_add_left (diff_radius α h k) _).trans (le_of_eq ?_))
    change weight h*radius h k^m + _ = _; dsimp [m]; ring
  rw [abs_mul]
  calc
    _ ≤ (((m:ℝ)+1)*weight h * (2*max (weight h) (weight k))^m)*weight k :=
      mul_le_mul (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos _ _) hr _) (by positivity)))
        (component _ _) (abs_nonneg _) (by positivity)
    _ ≤ (((m:ℝ)+1)*weight h * (2^m*(weight h^m+weight k^m)))*weight k := by rw [mul_pow]; gcongr
    _ = _ := by simp [C,m,pow_succ]; ring

private theorem nn (m : ℕ) (a : Mode → ℂ) (h : Mode) : 0 ≤ gain m a h :=
  mul_nonneg (pow_nonneg (weight_nonneg _) _) (norm_nonneg _)

/-- A generic estimate for any high/low commutator symbol whose geometric
input has already been checked. It applies directly to the full convolution. -/
theorem estimate_from_symbol (a u : Mode → ℂ) (d : ℕ) (b : Mode → Mode → ℝ) (result : Mode → ℂ)
    (bound : ∀ h k, |b h k| ≤ C d * (weight h^(d+1)*weight k + weight h*weight k^(d+1)))
    (calcSum : ∀ n, HasSum (fun h => (b h (n-h):ℂ)*a h*u (n-h)) (result n))
    (ha : Summable (mass 3 a)) (ham : Summable (mass (d+1) a))
    (hu : Summable (mass 3 u)) (hum : Summable (mass (d+1) u)) :
    Summable (fun n => ‖result n‖^2) ∧ (∑' n, ‖result n‖^2) ≤ rhs a u d := by
  classical
  have lm : 0 ≤ latticeMass := by
    change 0 ≤ ∑' k, 1/(weight k)^4
    exact tsum_nonneg fun k => by positivity
  have hc : 0 ≤ C d := by unfold C; positivity
  have sq (o : Finset Mode) : ∑ n ∈ o,(‖result n‖)^2 ≤ rhs a u d := by
    have lim : Tendsto (fun S : Finset Mode => ∑ n ∈ o, ‖∑ h ∈ S,(b h (n-h):ℂ)*a h*u (n-h)‖^2)
        atTop (𝓝 (∑ n ∈ o,‖result n‖^2)) := tendsto_finset_sum _ fun n _ => (calcSum n).norm.pow _
    apply le_of_tendsto' lim; intro S
    let T := inputs o S
    have pt (n : Mode) (hn : n∈o) : ‖∑ h ∈ S,(b h (n-h):ℂ)*a h*u (n-h)‖ ≤
        C d*(lowhigh S T a u d n + lowhigh T S u a d n) := by
      have flip : lowhigh T S u a d n = conv S T (gain (d+1) a) (gain 1 u) n := by
        unfold lowhigh conv; rw [Finset.sum_comm]; simp_rw [add_comm,mul_comm]
      rw [flip]; unfold lowhigh conv
      have inc (h : Mode) (hh : h∈S) : n-h ∈ T :=
        Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image.mpr ⟨h,hh,rfl⟩⟩
      have eqn (h k : Mode) : h+k=n ↔ k=n-h := by rw [add_comm,eq_sub_iff_add_eq]
      simp_rw [eqn]
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
      simp [inc h hh, abs_of_nonneg, gain, Complex.norm_real,Real.norm_eq_abs] 
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bound h (n-h)) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    have ybound (s t : Finset Mode) (A U : Mode → ℂ)
        (hA : Summable (mass 3 A)) (hU : Summable (mass (d+1) U)) :
        ∑ n ∈ o, (lowhigh s t A U d n)^2 ≤ latticeMass*en 3 A*en (d+1) U := by
      have A3 : energy s 3 A ≤ en 3 A := hA.sum_le_tsum _ (fun k _ => sq_nonneg _)
      have Um : energy t (d+1) U ≤ en (d+1) U := hU.sum_le_tsum _ (fun k _ => sq_nonneg _)
      apply (finite_young s t o _ _ (nn 1 A)).trans
      exact mul_le_mul ((low_by_three s A).trans (mul_le_mul_of_nonneg_left A3 lm)) Um
        (Finset.sum_nonneg fun k _ => sq_nonneg _) (mul_nonneg lm (tsum_nonneg fun k => sq_nonneg _))
    have each (n : Mode) (hn : n ∈ o) : ‖∑ h ∈ S, (b h (n-h):ℂ)*a h*u (n-h)‖^2 ≤
        2*(C d)^2*((lowhigh S T a u d n)^2+(lowhigh T S u a d n)^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (pt n hn) 2
      rw [mul_pow] at hh
      nlinarith [mul_nonneg (sq_nonneg (C d)) (sq_nonneg (lowhigh S T a u d n-lowhigh T S u a d n))]
    refine (Finset.sum_le_sum each).trans ?_
    rw [←Finset.mul_sum, Finset.sum_add_distrib]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (ybound S T a u ha hum) (ybound T S u a hu ham))
        (by positivity : 0 ≤ 2*(C d)^2)
      _ = _ := by unfold rhs; ring
  have sm := summable_of_sum_le (fun n => sq_nonneg ‖result n‖) sq
  exact ⟨sm,le_of_tendsto' sm.hasSum sq⟩

/-- The full m-th mixed coordinate derivative commutator for actual physical
multiplication. The factors of 2πi are removed from each differentiating
operator, as expressed by the two single-field Fourier identities below. -/
theorem physical_mixed (A U D V : Field) (i : Fin 3) (α : List (Fin 3)) (j : Fin 3)
    (hd : ∀ k, coeff D k = (k j:ℂ)*coeff U k)
    (hv : ∀ k, coeff V k = (poly (i::α) k:ℂ)*((k j:ℂ)*coeff U k))
    (ha : Summable (mass 3 (coeff A))) (ham : Summable (mass (α.length+1) (coeff A)))
    (hu : Summable (mass 3 (coeff U))) (hum : Summable (mass (α.length+1) (coeff U))) :
    let out := fun n => (poly (i::α) n:ℂ)*coeff (A*D) n-coeff (A*V) n
    Summable (fun n => ‖out n‖^2) ∧ (∑' n,‖out n‖^2) ≤ rhs (coeff A) (coeff U) α.length := by
  apply estimate_from_symbol (coeff A) (coeff U) α.length
    (fun h k => (poly (i::α) (h+k)-poly (i::α) k)*(k j:ℝ)) _ (mixed_symbol i α j) _ ha ham hu hum
  intro n
  apply (((product_formula A D n).mul_left (poly (i::α) n:ℂ)).sub (product_formula A V n)).congr_fun
  intro h
  change _ = (poly (i::α) n:ℂ)*(coeff A h * coeff D (n-h)) - coeff A h * coeff V (n-h)
  dsimp only
  rw [hd,hv,show h+(n-h)=n by abel]; push_cast; ring

#print axioms mixed_symbol
#print axioms physical_mixed
end
end Schlafli.MixedDerivativeCommutator

