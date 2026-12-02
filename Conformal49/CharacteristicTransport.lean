import Conformal49.CharacteristicReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Transport and the first oscillatory correction for the moving geometric operator. -/
namespace Conformal49.CharacteristicTransport
open Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open CharacteristicReduction

noncomputable section

abbrev Field := I → E → ℝ
def differential (φ : E → ℝ) (x : E) : X := fun i => directional φ i x
def symbol (G : E → W) (φ : E → ℝ) (x : E) : Mat :=
  pencil (principalCoefficient G x) (differential φ x)
def polar (G : E → W) (φ : E → ℝ) (i j : I) : Field := fun k x => right (symbol G φ x) i j k
def times (α : E → ℝ) (R : Field) : Field := fun k y => α y * R k y

theorem frequency_derivative (a : Coeff) (ξ v : X) :
    fderiv ℝ polynomial (a,ξ) (0,v) = gradient (a,ξ) ⬝ᵥ v := by
  have dec : (∑ i : I, v i • unitVector i) = v := by
    ext j; simp [Finset.sum_apply,unitVector,Pi.smul_apply,smul_eq_mul]
  have e : (0,v) = ∑ i : I, v i • ((0,unitVector i) : Coeff × X) := by
    ext1
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using dec.symm
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct,gradient]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def scalarTransport (G : E → W) (φ α : E → ℝ) (i j : I) (x : E) : ℝ :=
  α x * (left (symbol G φ x) i ⬝ᵥ reducedOperator G (polar G φ i j) x) +
  gradient (principalCoefficient G x, differential φ x) ⬝ᵥ differential α x

/-- Projecting the complete moving differential operator gives exactly one
transport equation, including the derivatives of the moving kernel vector. -/
theorem projected_operator (G : E → W) (φ α : E → ℝ) (i j : I) (x : E)
    (char : (symbol G φ x).det = 0) (cof : (symbol G φ x).adjugate i j ≠ 0)
    (hr : ∀ k, DifferentiableAt ℝ (polar G φ i j k) x) (ha : DifferentiableAt ℝ α x) :
    left (symbol G φ x) i ⬝ᵥ reducedOperator G (times α (polar G φ i j)) x =
      scalarTransport G φ α i j x := by
  unfold times
  rw [reducedOperator_mul G _ _ _ hr ha,dotProduct_add,dotProduct_smul,
    ← moving_pencil_action]
  change _ + (left (symbol G φ x) i ⬝ᵥ (pencil (principalCoefficient G x) (differential α x) *ᵥ
    right (symbol G φ x) i j)) = _
  exact congrArg (fun t : ℝ => α x * (left (symbol G φ x) i ⬝ᵥ reducedOperator G (polar G φ i j) x) + t)
    ((transport_symbol (principalCoefficient G x) (differential φ x) (differential α x) char cof).trans
      (frequency_derivative _ _ _))

def correction (G : E → W) (φ α : E → ℝ) (i j : I) (f : E → X) : Field :=
  fun k x => correct (symbol G φ x) i j (f x - reducedOperator G (times α (polar G φ i j)) x) k

theorem correction_iff_transport (G : E → W) (φ α : E → ℝ) (i j : I) (f : E → X) (x : E)
    (char : (symbol G φ x).det = 0) (cof : (symbol G φ x).adjugate i j ≠ 0)
    (hr : ∀ k, DifferentiableAt ℝ (polar G φ i j k) x) (ha : DifferentiableAt ℝ α x) :
    symbol G φ x *ᵥ (fun k => correction G φ α i j f k x) =
      f x - reducedOperator G (times α (polar G φ i j)) x ↔
    scalarTransport G φ α i j x = left (symbol G φ x) i ⬝ᵥ f x := by
  change _ *ᵥ correct _ _ _ _ = _ ↔ _
  rw [compatible_iff _ char cof, dotProduct_sub, projected_operator G φ α i j x char cof hr ha,
    sub_eq_zero,eq_comm]

theorem operator_add (G : E → W) (U V : Field) (x : E)
    (hu : ∀ k, DifferentiableAt ℝ (U k) x) (hv : ∀ k, DifferentiableAt ℝ (V k) x) :
    reducedOperator G (fun k y => U k y + V k y) x = reducedOperator G U x + reducedOperator G V x := by
  have jet : symGradient (fun k y => U k y + V k y) x = symGradient U x + symGradient V x := by
    ext p q
    simp [symGradient,directional,fderiv_add (hu _) (hv _)]
    ring
  unfold reducedOperator
  rw [jet]
  exact reducedRows_add _ _ _ _ _ _

private theorem scaled_symbol (G : E → W) (x ξ v : E) (s : ℝ) :
    reducedSymbol G x (s • ξ) v = s • reducedSymbol G x ξ v := by
  rw [reducedSymbol_swap G x (s • ξ) v,reducedSymbol_swap G x ξ v]
  exact (principalMap G x v).map_smul s ξ

def sine (ω : ℝ) (φ : E → ℝ) (x : E) := Real.sin (ω * φ x)
def cosineCorrection (ω : ℝ) (φ : E → ℝ) (x : E) := (-ω⁻¹) * Real.cos (ω * φ x)

private theorem trig_derivatives (ω : ℝ) (hn : ω ≠ 0) (φ : E → ℝ) (x : E)
    (hφ : DifferentiableAt ℝ φ x) :
    differential (sine ω φ) x = (ω * Real.cos (ω * φ x)) • differential φ x ∧
    differential (cosineCorrection ω φ) x = sine ω φ x • differential φ x := by
  have h := hφ.hasFDerivAt.const_mul ω
  constructor
  · ext k
    change fderiv ℝ (fun z => Real.sin (ω * φ z)) x (axis k) = _
    rw [h.sin.fderiv]
    simp [differential,directional,Pi.smul_apply]; ring
  · ext k
    change fderiv ℝ (fun z => (-ω⁻¹) * Real.cos (ω * φ z)) x (axis k) = _
    rw [(h.cos.const_mul (-ω⁻¹)).fderiv]
    simp [differential,directional,sine,Pi.smul_apply]
    field_simp
    ring

def wave (ω : ℝ) (φ : E → ℝ) (U B : Field) : Field :=
  fun k y => sine ω φ y * U k y + cosineCorrection ω φ y * B k y

/-- A real oscillatory trial solution, with an exact residual formula for the
full differential operator, including the derivative of the second amplitude. -/
theorem wave_identity (G : E → W) (ω : ℝ) (hn : ω ≠ 0) (φ : E → ℝ) (U B : Field) (f : E → X)
    (x : E) (hφ : DifferentiableAt ℝ φ x) (hU : ∀ k, DifferentiableAt ℝ (U k) x)
    (hB : ∀ k, DifferentiableAt ℝ (B k) x)
    (kernel : symbol G φ x *ᵥ (fun k => U k x) = 0)
    (eqn : symbol G φ x *ᵥ (fun k => B k x) = f x - reducedOperator G U x) :
    reducedOperator G (wave ω φ U B) x - sine ω φ x • f x =
      cosineCorrection ω φ x • reducedOperator G B x := by
  have ph := hφ.const_mul ω
  have hs : DifferentiableAt ℝ (sine ω φ) x := ph.sin
  have hc : DifferentiableAt ℝ (cosineCorrection ω φ) x := ph.cos.const_mul _
  obtain ⟨ds,dc⟩ := trig_derivatives ω hn φ x hφ
  unfold wave
  rw [operator_add G (fun k y => sine ω φ y * U k y) (fun k y => cosineCorrection ω φ y * B k y) x
    (fun k => hs.mul (hU k)) (fun k => hc.mul (hB k))]
  simp only [times,reducedOperator_mul G U _ x hU hs,reducedOperator_mul G B _ x hB hc]
  change (_ + reducedSymbol G x (differential (sine ω φ) x) _) +
    (_ + reducedSymbol G x (differential (cosineCorrection ω φ) x) _) - _ = _
  rw [ds,dc,scaled_symbol,scaled_symbol,← moving_pencil_action,← moving_pencil_action]
  simp only [symbol] at kernel eqn
  rw [kernel,eqn,smul_zero,add_zero,smul_sub]
  abel

/-- For each transported characteristic amplitude, applying the original moving
operator to the explicit wave recovers the data with an order 1/frequency error. -/
theorem geometric_wave_bound (G : E → W) (φ α : E → ℝ) (i j : I) (f : E → X) (x : E)
    (char : (symbol G φ x).det = 0) (cof : (symbol G φ x).adjugate i j ≠ 0)
    (hφ : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ α x)
    (hr : ∀ k, DifferentiableAt ℝ (polar G φ i j k) x)
    (hb : ∀ k, DifferentiableAt ℝ (correction G φ α i j f k) x)
    (transport : scalarTransport G φ α i j x = left (symbol G φ x) i ⬝ᵥ f x)
    {ω : ℝ} (hp : 0 < ω) :
    let B := correction G φ α i j f
    let U := times α (polar G φ i j)
    ‖reducedOperator G (wave ω φ U B) x - sine ω φ x • f x‖ ≤ ‖reducedOperator G B x‖ / ω := by
  dsimp only
  have kh : symbol G φ x *ᵥ (fun k => times α (polar G φ i j) k x) = 0 := by
    change symbol G φ x *ᵥ (α x • right (symbol G φ x) i j) = 0
    rw [Matrix.mulVec_smul,right_kernel _ char cof,smul_zero]
  rw [wave_identity G ω hp.ne' φ (times α (polar G φ i j)) (correction G φ α i j f) f x hφ
    (fun k => ha.mul (hr k)) hb kh
    ((correction_iff_transport G φ α i j f x char cof hr ha).mpr transport),norm_smul]
  simp only [cosineCorrection,Real.norm_eq_abs,abs_mul,abs_neg,abs_inv,abs_of_pos hp,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ω * φ x)) (inv_nonneg.mpr hp.le)

end
end Conformal49.CharacteristicTransport
