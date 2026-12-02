import Schlafli.DifferentiatedGalerkinFamily
import Schlafli.SmoothGalerkinLimitPhysical

namespace Schlafli.DifferentiatedGalerkinTrace
open Set Filter UnitAddTorus PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical
open scoped Topology
noncomputable section

theorem single {W : Finset Mode} (m : ℕ) (u : State W) (i : Comps) (k : W) :
    (‖u (i,k)‖*growth k^m)^2 ≤ sobMass m u := by
  have r : 1≤rho k := by unfold rho; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have gr : growth k ≤ rho k := by
    simp only [growth,rho,Fin.sum_univ_two,Nat.cast_add,Nat.cast_one,Nat.cast_max,Int.cast_natAbs,Int.cast_abs]
    apply add_le_add_left
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  unfold sobMass; rw [mass_sum]
  have h₁ := Finset.single_le_sum (f:=fun (j : Comps) => ‖multiplier (sob m) u (j,k)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (f:=fun (z : W) => ∑ j, ‖multiplier (sob m) u (j,z)‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  refine le_trans ?_ (h₁.trans h₂)
  simp only [multiplier,sob,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans r) _)]
  rw [mul_comm]
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (growth_pos _).le _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (growth_pos _).le gr _) (norm_nonneg _)) _

theorem trace_bound {a b : ℝ} {W : Finset Mode} (u : ℝ → State W) (hu : ContinuousOn u (Icc a b))
    (i : Comps) (q : Mode → ℂ) (s : ℕ) {P : ℝ} (hp : 0≤P)
    (hq : ∀ k, ‖q k‖ ≤ P*growth k^s) (t : Time a b) (x : Space) :
    ‖polynomial u hu i (fun _ => 1) q (t,x)‖^2 ≤ (P*SmoothGalerkinLimitTrials.radius)^2 * sobMass (s+3) (u t) := by
  let R := Real.sqrt (sobMass (s+3) (u t))
  have en : 0≤sobMass (s+3) (u t) := by unfold sobMass; rw [mass_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh (k : W) : ‖u t (i,k)‖*growth k^(s+3) ≤ R := by
    exact (Real.le_sqrt (mul_nonneg (norm_nonneg _) (pow_nonneg (growth_pos _).le _)) en).mpr (single _ _ _ _)
  have bound := block_bound W (fun k => u t (i,k)) q (fun _ => (1:ℂ)) hp (Real.sqrt_nonneg _)
    (fun _ _ => by norm_num) hq hh
  let f : Field := ∑ k : W, ((1:ℂ)*u t (i,k)*q k.val) • mFourier k.val
  have wf (y : Space) : polynomial u hu i (fun _ => 1) q (t,y) = f y := by
    rw [polynomial_eval]
    simp only [f,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,one_mul,mul_one]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [wf]
  have z := pow_le_pow_left₀ (norm_nonneg _) ((f.norm_coe_le_norm x).trans bound) 2
  have sq : R^2 = sobMass (s+3) (u t) := Real.sq_sqrt en
  refine z.trans_eq ?_; rw [mul_pow,mul_pow,sq]; ring

/-- The quantitative bound for every spatial multiplier transfers to the actual continuous
limit field in the closed-slab norm. The right side is exactly the uniform finite energy bound
at this time, so the two Sobolev derivative losses and all time-growth factors can be tracked. -/
theorem pass_bound {a b : ℝ} {W : ℕ → Finset Mode} (u : ∀ n, ℝ → State (W n)) (hu : ∀ n, ContinuousOn (u n) (Icc a b))
    (φ : ℕ → ℕ) (i : Comps) (q : Mode → ℂ) (s : ℕ) {P c : ℝ} (hp : 0≤P) (hc : 0≤c)
    (hq : ∀ k, ‖q k‖ ≤ P*growth k^s) (t : Time a b) (x : Space) (v : Slab a b)
    (hv : Tendsto (fun n => polynomial (u (φ n)) (hu (φ n)) i (fun _ => 1) q) atTop (𝓝 v))
    {B : ℝ} (bound : ∀ n, c*sobMass (s+3) (u n t) ≤ B) :
    c*‖v (t,x)‖^2 ≤ (P*SmoothGalerkinLimitTrials.radius)^2 * B := by
  have ht := ((continuous_eval_const (t,x)).tendsto v).comp hv
  apply le_of_tendsto' ((ht.norm.pow 2).const_mul c)
  intro n
  have h := mul_le_mul_of_nonneg_left (trace_bound (u (φ n)) (hu (φ n)) i q s hp hq t x) hc
  exact h.trans ((le_of_eq (mul_left_comm _ _ _)).trans (mul_le_mul_of_nonneg_left (bound (φ n)) (sq_nonneg _)))

def bound (a b c M G H : ℝ) (P F : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
  let low := coefficientBound 1 (P 1)
  let high := coefficientBound (d+1) (P (d+1))
  let base := baseBound a b c G H M low (sourceBound 1 (F 1))
  gronwallBound 0 ((G+H+M+M*(2*scale d*low))/c)
    (M*(2*(scale d*high*base+sourceBound (d+1) (F (d+1))))) (t-a)

theorem trajectory {a b : ℝ} (W : Finset Mode) (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field) (S D : ℝ → FiniteHilbertEnergy.Kernel Hilbert)
    {c M G H : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H) (P F : ℕ → ℝ)
    (data : ∀ m, 0<m → ∀ r∈Icc a b, DataAt m (A r) (B r) (f r) (P m) (F m))
    (u : ℝ → State W) (ini : u a=0)
    (eqn : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+force σ (f r)) (Icc a b) r)
    (t : ℝ) (ht : t∈Icc a b) : c*sobMass (d+1) (u t) ≤ bound a b c M G H P F d t := by
  have nr : 0 ≤ DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  have fn : 0≤sourceBound 1 (F 1) := by unfold sourceBound; positivity
  apply zero_data W d S D σ hs A B hc hm hg hh (sq_nonneg _) (sq_nonneg _) fn forms _ u _ ini eqn _ _ t ht
  · intro r hr
    have sqBound (m : ℕ) (hm' : 0<m) : Summable (weighted m (envelope (A r) (B r))) ∧
        (moment m (A r) (B r))^2 ≤ coefficientBound m (P m) := by
      have dat := data m hm' r hr
      have x := coefficient_moment m (A r) (B r) dat.firstOrder dat.orderZero
      have p : 0≤moment m (A r) (B r) := by
        unfold moment; apply tsum_nonneg; intro k; unfold weighted envelope scalarSize rho; positivity
      exact ⟨x.1,pow_le_pow_left₀ p x.2 2⟩
    exact ⟨(sqBound 1 (by decide)).1,(sqBound (d+1) (by omega)).1,(sqBound 1 (by decide)).2,(sqBound (d+1) (by omega)).2⟩
  · exact fun r hr => bounded_force σ hs 1 (f r) (data _ (by decide) r hr).forcing
  · exact fun r hr => bounded_force σ hs (d+1) (f r) (data _ (by omega) r hr).forcing

private theorem unit_gronwall (K ε t : ℝ) :
    gronwallBound 0 K ε t = gronwallBound 0 K 1 t * ε := by
  by_cases h : K=0
  · simp [gronwallBound,h,mul_comm]
  · simp [gronwallBound,h,div_eq_mul_inv]; ring

private theorem source_quadratic (m : ℕ) (f : ℝ) :
    sourceBound m f = sourceBound m 1*f^2 := by
  unfold sourceBound; ring

private theorem coefficient_quadratic (m : ℕ) (p : ℝ) :
    coefficientBound m p = coefficientBound m 1*p^2 := by
  unfold coefficientBound; ring

private theorem base_quadratic (a b c G H M low f : ℝ) :
    baseBound a b c G H M low (sourceBound 1 f) =
      baseBound a b c G H M low (sourceBound 1 1)*f^2 := by
  unfold baseBound
  rw [source_quadratic 1 f]
  rw [unit_gronwall (baseK G H M low c) (M*(2*(sourceBound 1 1*f^2))) (b-a),
      unit_gronwall (baseK G H M low c) (M*(2*sourceBound 1 1)) (b-a)]
  ring

def lowFactor (a b c M G H p : ℝ) (d : ℕ) (t : ℝ) :=
  gronwallBound 0 ((G+H+M+M*(2*scale d*coefficientBound 1 p))/c) 1 (t-a) * (2*M)

/-- Exact tame dependence: all high coefficient growth is linear after square roots,
and multiplies only low-order forcing. The growth factor is independent of both
the high coefficient norm and the high forcing norm. -/
theorem bound_factor (a b c M G H : ℝ) (P F : ℕ → ℝ) (d : ℕ) (t : ℝ) :
    bound a b c M G H P F d t = lowFactor a b c M G H (P 1) d t *
      ((scale d*coefficientBound (d+1) 1*baseBound a b c G H M (coefficientBound 1 (P 1)) (sourceBound 1 1)) *
        (P (d+1))^2*(F 1)^2 + sourceBound (d+1) 1*(F (d+1))^2) := by
  unfold bound lowFactor
  rw [unit_gronwall _ (M*(2*_)) (t-a),base_quadratic,coefficient_quadratic (d+1) (P (d+1)),
    source_quadratic (d+1) (F (d+1))]
  ring

#print axioms bound_factor
#print axioms trajectory
#print axioms pass_bound
end
end Schlafli.DifferentiatedGalerkinTrace

