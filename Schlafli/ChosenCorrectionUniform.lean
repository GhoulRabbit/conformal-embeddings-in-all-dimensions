import Schlafli.ChosenCorrectionNorm

namespace Schlafli.ChosenComponentNorm
open Set ParameterVariation PhysicalGalerkin ThreeMovingPencil ActualReconstructionBounds
open MovingMetricIdentity MovingEvolution PeriodicGeometricExtension ChosenStageSolver
open SeedFourierBallInverse ConcreteNewtonStage NewtonTorusSmoothing
open DifferentiatedGalerkinChartChosen
open scoped ContDiff
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1100000
set_option allowUnsafeReducibility true
attribute [local irreducible] ThreeMovingPencil.pivot MovingMetricIdentity.actualJet Matrix.det

/-- Quantification over these records puts both constants before any choice
of scales, orbit, physical fields or right-hand side. -/
structure LowStage (M G H K L C D : ℝ) where
  s : ℝ
  h : ℝ
  hh : 0≤h
  S : State
  g : Data
  go : Issued M G H s S g
  fixed : ∀ z m, m≤4 → physicalUpper (matrix s S.1 S.2.1 z) m K
  forceLow : ∀ i m, m≤3 → physicalUpper (forcing s S.1 S.2.1 S.2.2 (residual g) i) m (L*h)
  hu : ContDiffOn ℝ ∞ S.1 SeeleyNewtonTorus.solveBall
  hv : ContDiffOn ℝ ∞ S.2.1 SeeleyNewtonTorus.solveBall
  hw : ContDiffOn ℝ ∞ S.2.2 SeeleyNewtonTorus.solveBall
  he : ∀ i, ContDiffOn ℝ ∞ (fun x => residual g x i i) SeeleyNewtonTorus.solveBall
  pos : ∀ x ∈ SeeleyNewtonTorus.solveBall, 0<1+s*S.2.2 x
  good : ∀ x ∈ SeeleyNewtonTorus.solveBall, 2<(pivot (actualJet s S.1 S.2.1 x)).det
  coefLow : ∀ q r x, x∈SeeleyNewtonTorus.solveBall → jet 0 (coefficient s S.1 S.2.1 S.2.2 q r) x ≤ C
  inputLow : ∀ i x, x∈SeeleyNewtonTorus.solveBall →
    jet 0 (fun y => PhysicalRightInverse.datum s S.2.2 (residual g) y i i) x ≤ D*h

/-- The zeroth norm is linear in the low source size, with no power of a
cutoff frequency and no reference to a high norm of the source. -/
theorem low {M G H K L C D : ℝ} (hm : 0≤M) (kn : 0≤K) (ln : 0≤L)
    (cn : 0≤C) (dn : 0≤D) :
    ∃ B : ℝ, 0≤B ∧ ∀ p : LowStage M G H K L C D, ∀ q,
      normAt 0 (rawComponent (solve M G H p.s p.S p.g) q) ≤ B*p.h := by
  let I := LowStage M G H K L C D
  obtain ⟨B,bn,bb⟩ := physical (M:=M) (G:=G) (H:=H) (I:=I) (fun _ : I => (1:ℝ)) LowStage.h (fun _ => le_rfl)
    LowStage.hh hm LowStage.s (fun n => n.S.1) (fun n => n.S.2.1) (fun n => n.S.2.2)
    LowStage.g LowStage.go 0 K L kn ln (fun _ => K) (fun _ => L) (fun _ => kn) (fun _ => ln)
    LowStage.fixed LowStage.forceLow
    (fun n z m mb => by simpa using n.fixed z m (by omega))
    (fun n i m mb => by simpa using n.forceLow i m mb)
    LowStage.hu LowStage.hv LowStage.hw LowStage.he LowStage.pos (by intro n x hx; exact n.good x hx)
    0 (fun _ => C) (fun _ => D) (fun _ => cn) (fun _ => dn)
    (fun j hj n q r x hx => by
      rw [Nat.eq_zero_of_le_zero hj]
      simpa using n.coefLow q r x hx)
    (fun j hj n i x hx => by
      rw [Nat.eq_zero_of_le_zero hj]
      simpa using n.inputLow i x hx)
  exact ⟨B,bn,fun n q => by simpa using bb n q⟩

structure HighStage (M G H K L C₀ D₀ : ℝ) (k a : ℕ) (X Y C D : ℕ→ℝ)
    extends LowStage M G H K L C₀ D₀ where
  t : ℝ
  ht : 1≤t
  coeff : ∀ z m, m≤k+3 → physicalUpper (matrix s S.1 S.2.1 z) m (X m*t^m)
  force : ∀ i m, m≤k+3 →
    physicalUpper (forcing s S.1 S.2.1 S.2.2 (residual g) i) m (Y m*t^m*h)
  coef : ∀ j, j≤k → ∀ q r x, x∈SeeleyNewtonTorus.solveBall →
    jet j (coefficient s S.1 S.2.1 S.2.2 q r) x ≤ C j*t^(j+a)
  input : ∀ j, j≤k → ∀ i x, x∈SeeleyNewtonTorus.solveBall →
    jet j (fun y => PhysicalRightInverse.datum s S.2.2 (residual g) y i i) x ≤ D j*t^(j+1)*h

/-- High-order constants are selected before the scale and before its
stage, independent of the low estimate. Every component is read from
exactly the same issued raw correction as in low. -/
theorem high {M G H K L C₀ D₀ : ℝ} (hm : 0≤M) (kn : 0≤K) (ln : 0≤L)
    (k a : ℕ) (X Y C D : ℕ→ℝ) (xn : ∀ j,0≤X j) (yn : ∀ j,0≤Y j)
    (cn : ∀ j,0≤C j) (dn : ∀ j,0≤D j) :
    ∃ B : ℝ, 0≤B ∧ ∀ p : HighStage M G H K L C₀ D₀ k a X Y C D, ∀ q,
      normAt k (rawComponent (solve M G H p.s p.S p.g) q) ≤ B*p.t^(k+a+3)*p.h := by
  let I := HighStage M G H K L C₀ D₀ k a X Y C D
  exact physical (M:=M) (G:=G) (H:=H) (I:=I) (fun n:I => n.t) (fun n => n.h) (fun n => n.ht) (fun n => n.hh)
    hm (fun n => n.s) (fun n => n.S.1) (fun n => n.S.2.1) (fun n => n.S.2.2)
    (fun n => n.g) (fun n => n.go) k K L kn ln X Y xn yn
    (fun n => n.fixed) (fun n => n.forceLow) (fun n => n.coeff) (fun n => n.force)
    (fun n => n.hu) (fun n => n.hv) (fun n => n.hw) (fun n => n.he)
    (fun n => n.pos) (by intro n x hx; exact n.good x hx) a C D cn dn
    (fun j hj n => n.coef j hj) (fun j hj n => n.input j hj)

#print axioms low
#print axioms high
end
end Schlafli.ChosenComponentNorm
