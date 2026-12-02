import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Schlafli.PivotReconstruction
open Matrix
open scoped InnerProductSpace
noncomputable section

/-- The ten pivot equations reconstruct all unknowns. The four residual
    equations are exactly the obstruction to solving all fourteen rows. -/
theorem solve_rows {n k : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (C : Matrix k n ℝ) (hU : IsUnit U.det)
    (y : n → ℝ) (z : k → ℝ) :
    (∃! v : n → ℝ, U *ᵥ v = y ∧ C *ᵥ v = z) ↔
      (C * U⁻¹) *ᵥ y = z := by
  have recover (v : n → ℝ) (hv : U *ᵥ v = y) : v = U⁻¹ *ᵥ y := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  constructor
  · rintro ⟨v, ⟨h1,h2⟩, _⟩
    rw [← Matrix.mulVec_mulVec, ← recover v h1, h2]
  · intro hz
    refine ⟨U⁻¹ *ᵥ y, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
    · rwa [Matrix.mulVec_mulVec]
    · intro v hv
      exact recover v hv.1

private theorem recombine (a b g B dx dy v w H : ℝ) (ha : a ≠ 0)
    (hx : dx = v + B) (hy : dy = w + B)
    (hr : B + g*b = (dx+dy)/2-H/(2*a)) :
    (-2*a*b)*g + a*(v+w) = H := by
  rw [hx,hy] at hr
  field_simp [ha] at hr
  linarith only [hr]

/-- The local tangent and second-derivative row equations imply the actual
    linearized conformal metric equation. Directions u,v need not be unit. -/
theorem recover_metric {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (V Fi Fj : E → W) (Xi Xj : E → ℝ) (x u v : E) (a b H : ℝ)
    (ha : a ≠ 0) (hV : DifferentiableAt ℝ V x)
    (hi : DifferentiableAt ℝ Fi x) (hj : DifferentiableAt ℝ Fj x)
    (hXi : Xi =ᶠ[nhds x] (fun y => ⟪Fi y,V y⟫_ℝ))
    (hXj : Xj =ᶠ[nhds x] (fun y => ⟪Fj y,V y⟫_ℝ))
    (hessian : fderiv ℝ Fi x v = fderiv ℝ Fj x u)
    (row : ⟪fderiv ℝ Fi x v,V x⟫_ℝ + ⟪Fi x,Fj x⟫_ℝ * b =
      (fderiv ℝ Xi x v + fderiv ℝ Xj x u)/2 - H/(2*a)) :
    (-2*a*b)*⟪Fi x,Fj x⟫_ℝ +
      a*(⟪Fi x,fderiv ℝ V x v⟫_ℝ + ⟪Fj x,fderiv ℝ V x u⟫_ℝ) = H := by
  apply recombine _ _ _ _ _ _ _ _ _ ha _ _ row
  · rw [hXi.fderiv_eq, fderiv_inner_apply ℝ hi hV]
  · rw [hXj.fderiv_eq, fderiv_inner_apply ℝ hj hV, hessian]

/-- Norm interface for one stage of a tame solver at a fixed background.
    The low bound is independent of the high norm of the background. -/
structure Stage {X Y : Type*} (T : X → Y)
    (lowX : X → ℝ) (lowY : Y → ℝ)
    (highX : ℕ → X → ℝ) (highY : ℕ → Y → ℝ)
    (background : ℕ → ℝ) (loss : ℕ) : Prop where
  low : ∃ A ≥ 0, ∀ x, lowY (T x) ≤ A * lowX x
  high : ∀ s, ∃ C ≥ 0, ∀ x, highY s (T x) ≤
    C * (highX (s+loss) x + background (s+loss) * lowX x)

/-- The two losses add, and the high background occurs only to power one.
    In an application the scale can start at any fixed Sobolev threshold. -/
theorem stage_comp {X Y Z : Type*} {T : X → Y} {S : Y → Z}
    {lx : X → ℝ} {ly : Y → ℝ} {lz : Z → ℝ}
    {hx : ℕ → X → ℝ} {hy : ℕ → Y → ℝ} {hz : ℕ → Z → ℝ}
    {g : ℕ → ℝ} {a b : ℕ}
    (gl : Monotone g) (gp : ∀ s, 0 ≤ g s)
    (hl : ∀ x, 0 ≤ lx x) (hh : ∀ s x, 0 ≤ hx s x)
    (t : Stage T lx ly hx hy g a) (w : Stage S ly lz hy hz g b) :
    Stage (S ∘ T) lx lz hx hz g (b+a) := by
  obtain ⟨A,hA,t0⟩ := t.low
  obtain ⟨B,hB,w0⟩ := w.low
  constructor
  · refine ⟨B*A, mul_nonneg hB hA, fun x => ?_⟩
    simpa [mul_assoc] using (w0 (T x)).trans (mul_le_mul_of_nonneg_left (t0 x) hB)
  · intro s
    obtain ⟨C,hC,ts⟩ := t.high (s+b)
    obtain ⟨D,hD,ws⟩ := w.high s
    refine ⟨D*(C+A), mul_nonneg hD (add_nonneg hC hA), fun x => ?_⟩
    change hz s (S (T x)) ≤ _
    refine (ws (T x)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    have eg : g (s+b) * ly (T x) ≤ g (s+(b+a)) * (A*lx x) := by
      apply (mul_le_mul_of_nonneg_left (t0 x) (gp _)).trans
      apply mul_le_mul_of_nonneg_right (gl (by omega)) (mul_nonneg hA (hl _))
    have e := add_le_add (ts x) eg
    rw [Nat.add_assoc] at e
    calc
      _ ≤ _ := e
      _ ≤ _ := by nlinarith only [mul_nonneg hA (hh (s+(b+a)) x)]

#print axioms solve_rows
#print axioms recover_metric
#print axioms stage_comp
end
end Schlafli.PivotReconstruction
