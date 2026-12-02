import Schlafli.FourDimReconstruction

/-! The finite increment of the conformal metric in the smooth perturbation step. -/
namespace Schlafli.FourDimReconstruction

open scoped InnerProductSpace
noncomputable section

def metricEntry (F : E → W) (a : E → ℝ) (x : E) (i j : Fin 4) : ℝ :=
  a x * ⟪directional F i x, directional F j x⟫_ℝ

def firstVariation (F V : E → W) (a b : E → ℝ) (x : E) (i j : Fin 4) : ℝ :=
  b x * ⟪directional F i x, directional F j x⟫_ℝ +
  a x * (⟪directional F i x, directional V j x⟫_ℝ +
         ⟪directional F j x, directional V i x⟫_ℝ)

def metricRemainder (F V : E → W) (a b : E → ℝ) (x : E) (i j : Fin 4) : ℝ :=
  (a x + b x) * ⟪directional V i x, directional V j x⟫_ℝ +
  b x * (⟪directional F i x, directional V j x⟫_ℝ +
         ⟪directional F j x, directional V i x⟫_ℝ)

theorem metricEntry_add (F V : E → W) (a b : E → ℝ) (x : E) (i j : Fin 4)
    (hF : DifferentiableAt ℝ F x) (hV : DifferentiableAt ℝ V x) :
    metricEntry (F + V) (a + b) x i j =
      metricEntry F a x i j + firstVariation F V a b x i j + metricRemainder F V a b x i j := by
  have d (k : Fin 4) : directional (F + V) k x = directional F k x + directional V k x := by
    change directional (fun y => F y + V y) k x = _
    simp only [directional, fderiv_add hF hV, ContinuousLinearMap.add_apply]
  simp only [metricEntry, firstVariation, metricRemainder, Pi.add_apply, d,
    inner_add_left, inner_add_right, real_inner_comm (directional V i x) (directional F j x)]
  ring

/-- Pointwise quadratic control uniform in the tensor indices. The bound requires
only values of the scalar increment and first derivatives of the map increment. -/
theorem metricRemainder_le (F V : E → W) (a b : E → ℝ) (x : E) (i j : Fin 4)
    {A M ε : ℝ} (hA : |a x| ≤ A) (hb : |b x| ≤ ε) (hε : ε ≤ 1)
    (hF : ∀ k, ‖directional F k x‖ ≤ M) (hV : ∀ k, ‖directional V k x‖ ≤ ε) :
    |metricRemainder F V a b x i j| ≤ (A + 1 + 2*M)*ε^2 := by
  have hε' : 0 ≤ ε := (abs_nonneg _).trans hb
  have inn (u v : W) {s t : ℝ} (hu : ‖u‖ ≤ s) (hv : ‖v‖ ≤ t) :
      |⟪u,v⟫_ℝ| ≤ s*t :=
    (abs_real_inner_le_norm u v).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  have hcoef : |a x + b x| ≤ A+1 :=
    (abs_add_le _ _).trans (add_le_add hA (hb.trans hε))
  have cross :
      |⟪directional F i x,directional V j x⟫_ℝ +
       ⟪directional F j x,directional V i x⟫_ℝ| ≤ M*ε + M*ε :=
    (abs_add_le _ _).trans (add_le_add (inn _ _ (hF i) (hV j)) (inn _ _ (hF j) (hV i)))
  unfold metricRemainder
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (A+1)*(ε*ε) + ε*(M*ε+M*ε) :=
      add_le_add (mul_le_mul hcoef (inn _ _ (hV i) (hV j)) (abs_nonneg _)
        ((abs_nonneg _).trans hcoef)) (mul_le_mul hb cross (abs_nonneg _) hε')
    _ = _ := by ring

/-- When the linear correction solves the current residual exactly, all that
remains in the original nonlinear equation on this same set is the quadratic error. -/
theorem residual_after_correction {U : Set E} (F V : E → W) (a b : E → ℝ)
    (g : E → Fin 4 → Fin 4 → ℝ) (hF : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (hV : ∀ x ∈ U, DifferentiableAt ℝ V x)
    (hlin : ∀ x ∈ U, ∀ i j, firstVariation F V a b x i j = g x i j - metricEntry F a x i j)
    {A M ε : ℝ} (hε : ε ≤ 1) (ha : ∀ x ∈ U, |a x| ≤ A) (hb : ∀ x ∈ U, |b x| ≤ ε)
    (hDF : ∀ x ∈ U, ∀ k, ‖directional F k x‖ ≤ M)
    (hDV : ∀ x ∈ U, ∀ k, ‖directional V k x‖ ≤ ε) :
    ∀ x ∈ U, ∀ i j, |g x i j - metricEntry (F+V) (a+b) x i j| ≤ (A+1+2*M)*ε^2 := by
  intro x hx i j
  rw [metricEntry_add F V a b x i j (hF x hx) (hV x hx), hlin x hx i j]
  rw [show g x i j - (metricEntry F a x i j +
      (g x i j - metricEntry F a x i j) + metricRemainder F V a b x i j)
      = -(metricRemainder F V a b x i j) by ring, abs_neg]
  exact metricRemainder_le F V a b x i j (ha x hx) (hb x hx) hε (hDF x hx) (hDV x hx)

end
end Schlafli.FourDimReconstruction
