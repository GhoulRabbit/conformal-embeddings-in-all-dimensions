import Schlafli.SmoothGalerkinLimitTrials
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace Schlafli.SmoothGalerkinLimitPhysical
open Set Filter UnitAddTorus PhysicalGalerkin FilteredEvolution TorusEvolutionEnergy
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPDE
open scoped Topology NNReal
noncomputable section
set_option synthInstance.maxHeartbeats 120000

def polynomial {a b : ℝ} {W : Finset Mode} (v : ℝ → State W) (c : ContinuousOn v (Icc a b))
    (i : Comps) (j q : Mode → ℂ) : Slab a b :=
  ∑ k : W, (q k.val * j k.val) • waveTrace k.val (trace v c i k.val)

/-- Strong convergence of finite physical polynomials, including a moving
inner cutoff. The finite windows need not be nested. -/
theorem polynomial_limit {a b : ℝ} {W : ℕ → Finset Mode} (u : ∀ n, ℝ → State (W n))
    (c : ∀ n, ContinuousOn (u n) (Icc a b)) (h : Sobolev (a:=a) (b:=b) W u)
    (i : Comps) (q : Mode → ℂ) (s : ℕ) (C : ℝ) (cq : ∀ k, ‖q k‖ ≤ C*growth k^s)
    (J : ℕ → Mode → ℂ) (hj : ∀ n k, ‖J n k‖ ≤ 1) (jlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 1))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (z : Mode → Trace a b)
    (lim : ∀ k, Tendsto (fun n => trace (u (φ n)) (c (φ n)) i k) atTop (𝓝 (z k))) :
    Tendsto (fun n => polynomial (u (φ n)) (c (φ n)) i (J (φ n)) q) atTop (𝓝 (field z q)) := by
  let F (n : ℕ) (k : Mode) := (q k * J (φ n) k) • waveTrace k (trace (u (φ n)) (c (φ n)) i k)
  have sum_eq (n : ℕ) : (∑' k, F n k) = polynomial (u (φ n)) (c (φ n)) i (J (φ n)) q := by
    rw [tsum_eq_sum (s:=W (φ n)) (fun k hk => by
      have tr : trace (u (φ n)) (c (φ n)) i k=0 := by ext t; simp [trace,extend,hk]
      simp only [F,tr,map_zero]; ext p; simp)]
    exact (Finset.sum_attach (W (φ n)) (F n)).symm
  obtain ⟨B,hB,bd⟩ := trace_bound u c h (s+3)
  have hC : 0 ≤ C := by simpa [growth] using (norm_nonneg _).trans (cq 0)
  apply Tendsto.congr sum_eq
  apply tendsto_tsum_of_dominated_convergence (growth_summable.mul_left (C*B))
  · intro k; dsimp only [F]
    simpa only [mul_one] using ((tendsto_const_nhds (x:=q k)).mul ((jlim k).comp hφ.tendsto_atTop)).smul
      ((waveTrace k).continuous.tendsto _ |>.comp (lim k))
  · filter_upwards with n k
    change ‖(q k*J (φ n) k) • waveTrace k (trace (u (φ n)) (c (φ n)) i k)‖ ≤ _
    rw [norm_smul (q k*J (φ n) k) ((waveTrace k) (trace (u (φ n)) (c (φ n)) i k)),norm_mul]
    let U := trace (u (φ n)) (c (φ n)) i k
    have f : ‖waveTrace k U‖ ≤ ‖U‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr; intro x
      change ‖U x.1*mFourier k x.2‖ ≤ ‖U‖
      rw [norm_mul]
      exact (mul_le_mul (U.norm_coe_le_norm _) (((mFourier k).norm_coe_le_norm _).trans_eq (mFourier_norm (n:=k)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    refine (mul_le_mul ((mul_le_mul_of_nonneg_left (hj _ _) (norm_nonneg _)).trans_eq (mul_one _)
      |>.trans (cq k)) f (norm_nonneg _) (mul_nonneg hC (pow_nonneg (growth_pos _).le _))).trans ?_
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (growth_pos _) _)]
    change C*growth k^s * ‖U‖ * growth k^3 ≤ _
    have H := mul_le_mul_of_nonneg_left (bd (φ n) i k) hC
    change C*(‖U‖*growth k^(s+3)) ≤ _ at H
    rw [pow_add] at H; nlinarith only [H]

theorem polynomial_eval {a b : ℝ} {W : Finset Mode} (u : ℝ → State W)
    (c : ContinuousOn u (Icc a b)) (i : Comps) (j q : Mode → ℂ) (t : Time a b) (x : Space) :
    polynomial u c i j q (t,x) = ∑ k : W, q k.val*j k.val*(u t.val (i,k)*mFourier k.val x) := by
  simp only [polynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  change _ * (extend (u t.val) i k.val * _) = _
  simp only [extend,dif_pos k.property]

theorem physical_slice {a b : ℝ} (ab : a ≤ b) {W : Finset Mode} (u : ℝ → State W)
    (c : ContinuousOn u (Icc a b)) (i : Comps) (j : Mode → ℝ) (t : ℝ) (ht : t ∈ Icc a b) :
    slice ab (polynomial u c i (fun k => (j k:ℂ)) (fun _ => 1)) t = synth (damp j (u t)) i ∧
    ∀ d, slice ab (polynomial u c i (fun k => (j k:ℂ)) (fun k => mult k d)) t =
      part (damp j (u t)) i d := by
  constructor
  · ext x
    change polynomial u c i _ _ (projIcc a b ab t,x) = _
    rw [projIcc_of_mem ab ht,polynomial_eval]
    simp [synth,damp,ContinuousMap.sum_apply,mul_assoc]
  · intro d; ext x
    change polynomial u c i _ _ (projIcc a b ab t,x) = _
    rw [projIcc_of_mem ab ht,polynomial_eval]
    simp [part,damp,ContinuousMap.sum_apply,mul_assoc,mul_left_comm]

theorem pass_partial {a b : ℝ} (uN dN : ℕ → Slab a b) (u d : Slab a b)
    (cu : Tendsto uN atTop (𝓝 u)) (cd : Tendsto dN atTop (𝓝 d))
    (t : Time a b) (p : ℝ → Space)
    (der : ∀ n x, HasDerivAt (fun r => uN n (t,p r)) (dN n (t,p x)) x) (x : ℝ) :
    HasDerivAt (fun r => u (t,p r)) (d (t,p x)) x := by
  apply hasDerivAt_of_tendstoUniformly (l:=atTop) (f:=fun n r => uN n (t,p r)) (f':=fun n r => dN n (t,p r)) (g:=fun r => u (t,p r)) (g':=fun r => d (t,p r))
  · rw [Metric.tendstoUniformly_iff]
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp cd ε he] with n hn y
    exact ((ContinuousMap.dist_apply_le_dist (t,p y)).trans_lt (by simpa [dist_comm] using hn))
  · exact Eventually.of_forall der
  · exact fun y => (continuous_eval_const (t,p y)).tendsto _ |>.comp cu

#print axioms physical_slice
#print axioms polynomial_limit
#print axioms pass_partial
end
end Schlafli.SmoothGalerkinLimitPhysical