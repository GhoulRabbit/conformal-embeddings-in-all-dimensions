import Schlafli.DifferentiatedGalerkinReconstructionFinite
import Schlafli.ChosenTraceGeometry

namespace Schlafli.DifferentiatedGalerkinSeedCorrection
open Set ParameterVariation PhysicalGalerkin SpatialJetSmooth SpatialJetCalculus
open RealCauchyRightInverse TorusCauchyRightInverse ActualReconstructionBounds
open ThreeMovingPencil MovingMetricIdentity MovingEvolution DifferentiatedGalerkinMixedGrowth
open DifferentiatedGalerkinChartChosen PeriodicGeometricExtension
open SmoothGalerkinLimitJets SmoothGalerkinLimitSpectral SmoothGalerkinLimitDataJets
open scoped ContDiff
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 950000

/-- Uniform finite-order ordinary derivatives of precisely the six scaled increments
specified by the seed selector. All right-hand-side estimates are on the physical chart,
with every order counted. Order k asks for the original PDE data only through k+3,
the undifferentiated background through four, and the reconstruction data through k. -/
theorem uniform {I : Type*} (T₀ h : I → ℝ) (ht : ∀ n,1≤T₀ n) (hh : ∀ n,0≤h n)
    {M G H : ℝ} (hm : 0≤M) (s : I→ℝ)
    (u : I→T→T) (v : I→T→N) (w : I→T→ℝ) (e : I→T→J3)
    (sol : ∀ n, SeedBallTrace.Solution M G H (s n) (u n) (v n) (w n) (e n))
    (k : ℕ) (K L : ℝ) (kn : 0≤K) (ln : 0≤L) (X Y : ℕ → ℝ) (xn : ∀ m,0≤X m) (yn : ∀ m,0≤Y m)
    (fixed : ∀ n z m, m≤4 → physicalUpper (matrix (s n) (u n) (v n) z) m K)
    (forceLow : ∀ n i m, m≤3 → physicalUpper (forcing (s n) (u n) (v n) (w n) (e n) i) m (L*h n))
    (coeff : ∀ n z m, m≤k+3 → physicalUpper (matrix (s n) (u n) (v n) z) m (X m*(T₀ n)^m))
    (force : ∀ n i m, m≤k+3 → physicalUpper (forcing (s n) (u n) (v n) (w n) (e n) i) m (Y m*(T₀ n)^m*h n))
    {R : ℝ} (hr : R≤1/6) (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R))
    (hv : ∀ n, ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R)) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R))
    (he : ∀ n i, ContDiffOn ℝ ∞ (fun x => e n x i i) (Metric.ball 0 R))
    (pos : ∀ n x, x∈Metric.ball 0 R → 0<1+s n*w n x)
    (good : ∀ n x, x∈Metric.ball 0 R → 2<(pivot (actualJet (s n) (u n) (v n) x)).det)
    (a : ℕ) (C D : ℕ→ℝ) (cn : ∀ j,0≤C j) (dn : ∀ j,0≤D j)
    (coef : ∀ j,j≤k → ∀ n q r x, x∈Metric.ball 0 R →
      jet j (coefficient (s n) (u n) (v n) (w n) q r) x ≤ C j*(T₀ n)^(j+a))
    (input : ∀ j,j≤k → ∀ n i x, x∈Metric.ball 0 R →
      jet j (fun y => PhysicalRightInverse.datum (s n) (w n) (e n) y i i) x ≤ D j*(T₀ n)^(j+1)*h n) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x, x∈Metric.ball 0 R →
      jet k (fun y => scale (s n) (w n) q y * SeedBallTrace.correction (s n) (u n) (v n) (w n) (e n) (sol n).V y q) x
        ≤ B*(T₀ n)^(k+a+3)*h n := by
  let U := fun n (i : Comps) => jets (fun z => (sol n).ζ (i,z))
  have towers (n i) : Tower (U n i) := PhysicalInputJetTower.tower _ (series_jets _ ((sol n).trace.rapid i))
  have sm (n i) : smooth zero_le_one ∞ (U n i) := ChosenTraceGeometry.joint _ (sol n).trace i
  have mix := given_solution T₀ h ht hh hm s u v w e sol (k+1) K L kn ln X Y xn yn fixed forceLow coeff force
  let m := fun n => (T₀ n)^2*h n
  have small (n) : h n≤m n := le_mul_of_one_le_left (hh n) (one_le_pow₀ (ht n))
  obtain ⟨B,bnn,bound⟩ := DifferentiatedGalerkinReconstructionFinite.corrections_vary U T₀ m ht
    (fun n => mul_nonneg (sq_nonneg _) (hh n)) towers sm k (fun i q z cap => mix q i z cap)
    hr s u v w e hu hv hw he pos good a C D cn dn coef
    (fun j jl n i x hx => (input j jl n i x hx).trans (mul_le_mul_of_nonneg_left (small n)
      (mul_nonneg (dn j) (pow_nonneg (zero_le_one.trans (ht n)) _))))
  refine ⟨B,bnn,fun n q x hx => ?_⟩
  have recover := ChosenTraceGeometry.chosen_solution _ (sol n).trace
  change jet k (ActualReconstructionBounds.correction (s n) (u n) (v n) (w n)
    (realSolution (TorusCauchyRightInverse.shift (readSlab (sol n).V) TorusCauchyRightInverse.center))
    (PhysicalRightInverse.datum (s n) (w n) (e n)) q) x ≤ _
  rw [recover]
  apply (bound n q x hx).trans_eq
  simp only [m,show k+a+3=(k+a+1)+2 by omega,pow_add]; ring

theorem corrections {I : Type*} (T₀ h : I → ℝ) (ht : ∀ n,1≤T₀ n) (hh : ∀ n,0≤h n)
    {M G H : ℝ} (hm : 0≤M) (s : ℝ)
    (u : I→T→T) (v : I→T→N) (w : I→T→ℝ) (e : I→T→J3)
    (sol : ∀ n, SeedBallTrace.Solution M G H s (u n) (v n) (w n) (e n))
    (k : ℕ) (K L : ℝ) (kn : 0≤K) (ln : 0≤L) (X Y : ℕ → ℝ) (xn : ∀ m,0≤X m) (yn : ∀ m,0≤Y m)
    (fixed : ∀ n z m, m≤4 → physicalUpper (matrix s (u n) (v n) z) m K)
    (forceLow : ∀ n i m, m≤3 → physicalUpper (forcing s (u n) (v n) (w n) (e n) i) m (L*h n))
    (coeff : ∀ n z m, m≤k+3 → physicalUpper (matrix s (u n) (v n) z) m (X m*(T₀ n)^m))
    (force : ∀ n i m, m≤k+3 → physicalUpper (forcing s (u n) (v n) (w n) (e n) i) m (Y m*(T₀ n)^m*h n))
    {R : ℝ} (hr : R≤1/6) (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R))
    (hv : ∀ n, ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R)) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R))
    (he : ∀ n i, ContDiffOn ℝ ∞ (fun x => e n x i i) (Metric.ball 0 R))
    (pos : ∀ n x, x∈Metric.ball 0 R → 0<1+s*w n x)
    (good : ∀ n x, x∈Metric.ball 0 R → 2<(pivot (actualJet s (u n) (v n) x)).det)
    (a : ℕ) (C D : ℕ→ℝ) (cn : ∀ j,0≤C j) (dn : ∀ j,0≤D j)
    (coef : ∀ j,j≤k → ∀ n q r x, x∈Metric.ball 0 R →
      jet j (coefficient s (u n) (v n) (w n) q r) x ≤ C j*(T₀ n)^(j+a))
    (input : ∀ j,j≤k → ∀ n i x, x∈Metric.ball 0 R →
      jet j (fun y => PhysicalRightInverse.datum s (w n) (e n) y i i) x ≤ D j*(T₀ n)^(j+1)*h n) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x, x∈Metric.ball 0 R →
      jet k (fun y => scale s (w n) q y * SeedBallTrace.correction s (u n) (v n) (w n) (e n) (sol n).V y q) x
        ≤ B*(T₀ n)^(k+a+3)*h n := by
  apply uniform T₀ h ht hh hm (fun _ => s) u v w e sol k K L kn ln X Y xn yn _ _ _ _ hr hu hv hw he _ _ a C D cn dn _ _
  all_goals dsimp only
  all_goals assumption

#print axioms uniform
#print axioms corrections
end
end Schlafli.DifferentiatedGalerkinSeedCorrection
