import Schlafli.DifferentiatedGalerkinSeedCorrection

namespace Schlafli.DifferentiatedGalerkinSeparated
open Set ParameterVariation PhysicalGalerkin ActualReconstructionBounds ThreeMovingPencil MovingMetricIdentity MovingEvolution
open DifferentiatedGalerkinChartChosen PeriodicGeometricExtension
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {I : Type*}

structure Data (T₀ h : I → ℝ) (s : I→ℝ) (u : I→T→T) (v : I→T→N) (w : I→T→ℝ) (e : I→T→J3)
    (k a : ℕ) (R K : ℝ) (X Y C D : ℕ→ℝ) : Prop where
  fixed : ∀ n z m, m≤4 → physicalUpper (matrix (s n) (u n) (v n) z) m K
  coeff : ∀ n z m, m≤k+3 → physicalUpper (matrix (s n) (u n) (v n) z) m (X m*(T₀ n)^m)
  force : ∀ n i m, m≤k+3 → physicalUpper (forcing (s n) (u n) (v n) (w n) (e n) i) m (Y m*(T₀ n)^m*h n)
  hu : ∀ n, ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R)
  hv : ∀ n, ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R)
  hw : ∀ n, ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R)
  he : ∀ n i, ContDiffOn ℝ ∞ (fun x => e n x i i) (Metric.ball 0 R)
  pos : ∀ n x, x∈Metric.ball 0 R → 0<1+s n*w n x
  good : ∀ n x, x∈Metric.ball 0 R → 2<(pivot (actualJet (s n) (u n) (v n) x)).det
  coef : ∀ j,j≤k → ∀ n q r x, x∈Metric.ball 0 R →
      jet j (coefficient (s n) (u n) (v n) (w n) q r) x ≤ C j*(T₀ n)^(j+a)
  input : ∀ j,j≤k → ∀ n i x, x∈Metric.ball 0 R →
      jet j (fun y => PhysicalRightInverse.datum (s n) (w n) (e n) y i i) x ≤ D j*(T₀ n)^(j+1)*h n

variable {T₀ h s : I→ℝ} {u : I→T→T} {v : I→T→N} {w : I→T→ℝ} {e : I→T→J3}
  {k a : ℕ} {R K : ℝ} {X Y C D : ℕ→ℝ} {M G H : ℝ}
  (sol : ∀ n, SeedBallTrace.Solution M G H (s n) (u n) (v n) (w n) (e n))

/-- Convert the order-three force needed for the basic energy into the amplitude:
the same finite-order hypothesis now covers low forcing and every differentiated
forcing. Only the low C4 coefficient bound stays unweighted. -/
theorem amplified (ht : ∀ n,1≤T₀ n) (hn : ∀ n,0≤h n) (hm : 0≤M) (hr : R≤1/6)
    (kn : 0≤K) (xn : ∀ j,0≤X j) (yn : ∀ j,0≤Y j) (cn : ∀ j,0≤C j) (dn : ∀ j,0≤D j)
    (data : Data T₀ h s u v w e k a R K X Y C D) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x,x∈Metric.ball 0 R →
      jet k (fun y => scale (s n) (w n) q y * SeedBallTrace.correction (s n) (u n) (v n) (w n) (e n) (sol n).V y q) x
        ≤ B*(T₀ n)^(k+a+6)*h n := by
  let h' := fun n => (T₀ n)^3*h n
  have ht' n := zero_le_one.trans (ht n)
  have hh' n : 0≤h' n := mul_nonneg (pow_nonneg (ht' n) _) (hn n)
  have up n : h n≤h' n := le_mul_of_one_le_left (hn n) (one_le_pow₀ (ht n))
  let L := ∑ j∈Finset.range 4,Y j
  obtain ⟨B,bn,bound⟩ := DifferentiatedGalerkinSeedCorrection.uniform T₀ h' ht hh' hm s u v w e sol k K L kn
    (Finset.sum_nonneg fun j _ => yn j) X Y xn yn data.fixed (by
      intro n i j hj x hx
      apply (data.force n i j (by omega) x hx).trans
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (Finset.single_le_sum (f:=Y) (fun t _ => yn t) (Finset.mem_range.mpr (by omega)))
        (pow_le_pow_right₀ (ht n) hj) (pow_nonneg (ht' n) _) (Finset.sum_nonneg fun t _ => yn t)) (hn n))
    data.coeff (fun n i j jm x hx => (data.force n i j jm x hx).trans
      (mul_le_mul_of_nonneg_left (up n) (mul_nonneg (yn j) (pow_nonneg (ht' n) _))))
    hr data.hu data.hv data.hw data.he data.pos data.good a C D cn dn data.coef
    (fun j jm n i x hx => (data.input j jm n i x hx).trans
      (mul_le_mul_of_nonneg_left (up n) (mul_nonneg (dn j) (pow_nonneg (ht' n) _))))
  refine ⟨B,bn,fun n q x hx => (bound n q x hx).trans_eq ?_⟩
  simp only [h',show k+a+6=(k+a+3)+3 by omega,pow_add];ring

/-- Tail index p can itself be part of a sample, e.g. I = Stages × ℕ. Parameter B
is outside both sample and tail-order quantifiers, so the multiplier of the
measured error is independent of its independently prescribed remainder. -/
theorem separated (ht : ∀ n,1≤T₀ n) (ε d : I→ℝ) (p : I→ℕ) (en : ∀ n,0≤ε n) (dn₀ : ∀ n,0≤d n)
    (hm : 0≤M) (hr : R≤1/6) (kn : 0≤K)
    (xn : ∀ j,0≤X j) (yn : ∀ j,0≤Y j) (cn : ∀ j,0≤C j) (dn : ∀ j,0≤D j)
    (data : Data T₀ (fun n => ε n+d n/(T₀ n)^(p n+(k+a+6))) s u v w e k a R K X Y C D) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x,x∈Metric.ball 0 R →
      jet k (fun y => scale (s n) (w n) q y * SeedBallTrace.correction (s n) (u n) (v n) (w n) (e n) (sol n).V y q) x
        ≤ B*(T₀ n)^(k+a+6)*ε n+B*d n/(T₀ n)^(p n) := by
  have pos n : 0<T₀ n := zero_lt_one.trans_le (ht n)
  obtain ⟨B,bn,bd⟩ := amplified sol ht
    (fun n => add_nonneg (en n) (div_nonneg (dn₀ n) (pow_nonneg (pos n).le _))) hm hr kn xn yn cn dn data
  refine ⟨B,bn,fun n q x hx => (bd n q x hx).trans_eq ?_⟩
  rw [pow_add (T₀ n) (p n) (k+a+6)]
  field_simp [(pos n).ne'];ring

#print axioms amplified
#print axioms separated
end
end Schlafli.DifferentiatedGalerkinSeparated
