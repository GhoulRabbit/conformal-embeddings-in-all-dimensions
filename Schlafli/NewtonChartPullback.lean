import Schlafli.NewtonSourceProducts
import Schlafli.FourierChartJets

namespace Schlafli.NewtonChartPullback
open NewtonSourceProducts FourierRawJetBounds FourierChartJets
open scoped ContDiff
noncomputable section

/-- Fixed smooth periodic chart: composition preserves the amplitude and the
linear exponent in the cutoff uniformly for any compact cylinder. -/
theorem compact_pull {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (φ : X→Y) (smooth : ContDiff ℝ ∞ φ) (K : Set X) (compact : IsCompact K)
    (D : Set Y) (op : IsOpen D) (inside : ∀ x,φ x∈D) {T h : I→ℝ} (ht : ∀ i,1≤T i)
    (hh : ∀ i,0≤h i) {q : ℕ} (f : I→Y→ℝ) (b : Bounds T h D q f) :
    Bounds T h K q (fun i => f i ∘ φ) := by
  refine ⟨fun i => (b.smooth i).comp smooth.contDiffOn (fun x _ => inside x),?_⟩
  intro j hj
  let B (m : Fin (j+1)) := Classical.choose (b.estimate m.val ((Nat.lt_succ_iff.mp m.isLt).trans hj))
  have bs (m : Fin (j+1)) := Classical.choose_spec (b.estimate m.val ((Nat.lt_succ_iff.mp m.isLt).trans hj))
  let A := ∑ m : Fin (j+1), B m
  have hA : 0≤A := Finset.sum_nonneg (fun m _ => (bs m).1)
  have each (m : Fin (j+1)) := compact.exists_bound_of_continuousOn
    (smooth.continuous_iteratedFDeriv (m:=m.val) (finite_le _)).continuousOn
  choose C hC using each
  let L := 1+∑ m : Fin (j+1), |C m|
  have hL : 1≤L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨j.factorial*A*L^j,by positivity,?_⟩
  intro i x hx
  have out (k : ℕ) (hk : k≤j) : ‖iteratedFDerivWithin ℝ k (f i) D (φ x)‖≤A*(T i)^j*h i := by
    let m : Fin (j+1) := ⟨k,by omega⟩
    have ba : B m≤A := Finset.single_le_sum (fun m _ => (bs m).1) (Finset.mem_univ m)
    rw [iteratedFDerivWithin_of_isOpen k op (inside x)]
    exact ((bs m).2 i _ (inside x)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ba (pow_le_pow_right₀ (ht i) hk) (pow_nonneg (zero_le_one.trans (ht i)) _) hA) (hh i))
  have ins (k : ℕ) (hk : 1 ≤ k) (kj : k≤j) : ‖iteratedFDerivWithin ℝ k φ Set.univ x‖≤L^k := by
    let m : Fin (j+1) := ⟨k,by omega⟩
    rw [iteratedFDerivWithin_univ]
    have le : |C m|≤∑ m : Fin (j+1),|C m| := Finset.single_le_sum (f:=fun j : Fin (j+1) => |C j|) (fun l _ => abs_nonneg (C l)) (Finset.mem_univ m)
    have lm : |C m| ≤ L := le.trans (le_add_of_nonneg_left zero_le_one)
    exact ((hC m x hx).trans ((le_abs_self _).trans lm)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL hk)
  have z := norm_iteratedFDerivWithin_comp_le (b.smooth i) smooth.contDiffOn (finite_le j) op.uniqueDiffOn
    (uniqueDiffOn_univ (𝕜:=ℝ)) (fun x _ => inside x) (Set.mem_univ x) out ins
  rw [iteratedFDerivWithin_univ] at z
  exact z.trans_eq (by ring)

/-- The actual bounded three-dimensional chart, in the same coordinates as
the local right inverse. The domain of physical data is the open unit ball. -/
theorem periodic_pull {I : Type*} (K : Set ChartDirectionEstimate.Cyl) (compact : IsCompact K)
    {T h : I→ℝ} (ht : ∀ i,1≤T i) (hh : ∀ i,0≤h i) {q : ℕ} (f : I→NewtonPhysicalBounds.P→ℝ)
    (b : Bounds T h (Metric.ball 0 1) q f) :
    Bounds T h K q (fun i => f i ∘ φ) := by
  have inside (x : ChartDirectionEstimate.Cyl) : φ x ∈ Metric.ball (0 : NewtonPhysicalBounds.P) 1 := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (PeriodicBallChart.global_physical_bound (GlobalPeriodicInput.chart x)).trans_lt (by norm_num)
  exact compact_pull φ PeriodicBallChart.physical_smooth K compact _ Metric.isOpen_ball inside ht hh f b
#print axioms periodic_pull
end
end Schlafli.NewtonChartPullback
