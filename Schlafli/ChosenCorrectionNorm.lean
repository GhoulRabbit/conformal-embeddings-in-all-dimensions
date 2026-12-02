import Schlafli.ChosenComponentNorm
import Schlafli.DifferentiatedGalerkinSeedCorrection

namespace Schlafli.ChosenComponentNorm
open Set ParameterVariation PhysicalGalerkin SpatialJetSmooth SpatialJetCalculus
open RealCauchyRightInverse TorusCauchyRightInverse ActualReconstructionBounds
open ThreeMovingPencil MovingMetricIdentity MovingEvolution DifferentiatedGalerkinMixedGrowth
open DifferentiatedGalerkinChartChosen PeriodicGeometricExtension
open SmoothGalerkinLimitJets SmoothGalerkinLimitSpectral SmoothGalerkinLimitDataJets
open ChosenStageSolver SeedFourierBallInverse ConcreteNewtonStage NewtonTorusSmoothing
open scoped ContDiff
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 950000

theorem physical {I : Type*} (T₀ h : I → ℝ) (ht : ∀ n,1≤T₀ n) (hh : ∀ n,0≤h n)
    {M G H : ℝ} (hm : 0≤M) (s : I→ℝ)
    (u : I→T→T) (v : I→T→N) (w : I→T→ℝ) (g : I → Data)
    (go : ∀ n, Issued M G H (s n) (u n,v n,w n) (g n))
    (k : ℕ) (K L : ℝ) (kn : 0≤K) (ln : 0≤L) (X Y : ℕ → ℝ) (xn : ∀ m,0≤X m) (yn : ∀ m,0≤Y m)
    (fixed : ∀ n z m, m≤4 → physicalUpper (matrix (s n) (u n) (v n) z) m K)
    (forceLow : ∀ n i m, m≤3 → physicalUpper (forcing (s n) (u n) (v n) (w n) (residual (g n)) i) m (L*h n))
    (coeff : ∀ n z m, m≤k+3 → physicalUpper (matrix (s n) (u n) (v n) z) m (X m*(T₀ n)^m))
    (force : ∀ n i m, m≤k+3 → physicalUpper (forcing (s n) (u n) (v n) (w n) (residual (g n)) i) m (Y m*(T₀ n)^m*h n))
     (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (SeeleyNewtonTorus.solveBall))
    (hv : ∀ n, ContDiffOn ℝ ∞ (v n) (SeeleyNewtonTorus.solveBall)) (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (SeeleyNewtonTorus.solveBall))
    (he : ∀ n i, ContDiffOn ℝ ∞ (fun x => residual (g n) x i i) (SeeleyNewtonTorus.solveBall))
    (pos : ∀ n x, x∈SeeleyNewtonTorus.solveBall → 0<1+s n*w n x)
    (good : ∀ n x, x∈SeeleyNewtonTorus.solveBall → 2<(pivot (actualJet (s n) (u n) (v n) x)).det)
    (a : ℕ) (C D : ℕ→ℝ) (cn : ∀ j,0≤C j) (dn : ∀ j,0≤D j)
    (coef : ∀ j,j≤k → ∀ n q r x, x∈SeeleyNewtonTorus.solveBall →
      jet j (coefficient (s n) (u n) (v n) (w n) q r) x ≤ C j*(T₀ n)^(j+a))
    (input : ∀ j,j≤k → ∀ n i x, x∈SeeleyNewtonTorus.solveBall →
      jet j (fun y => PhysicalRightInverse.datum (s n) (w n) (residual (g n)) y i i) x ≤ D j*(T₀ n)^(j+1)*h n) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q, normAt k (rawComponent (solve M G H (s n) (u n,v n,w n) (g n)) q) ≤
        B*(T₀ n)^(k+a+3)*h n := by
  apply of_jets T₀ h ht hh s (fun n => (u n,v n,w n)) g go k a
  intro l hl
  obtain ⟨B,hB,bd⟩ := DifferentiatedGalerkinSeedCorrection.uniform T₀ h ht hh hm
    s u v w (fun n => residual (g n)) (fun n => (selected (go n)).val) l K L kn ln X Y xn yn
    fixed forceLow (fun n z m hm => coeff n z m (by omega)) (fun n i m hm => force n i m (by omega))
    (R:=1/100) (by norm_num) hu hv hw he pos good a C D cn dn
    (fun j hj => coef j (hj.trans hl)) (fun j hj => input j (hj.trans hl))
  exact ⟨B,hB,fun n q x hx => bd n q x (contains_box (by norm_num) hx)⟩

#print axioms physical
end
end Schlafli.ChosenComponentNorm
