import Schlafli.FourMetricRemainder

/-! The moving reduced first-order operator and its actual principal symbol. -/
namespace Schlafli.FourDimReconstruction
open Matrix
noncomputable section

private abbrev Field := Fin 4 → E → ℝ

/-- Apply the four remaining equations after eliminating the ten pivot variables. -/
def reducedRows (F : E → W) (x : E) (u : Fin 4 → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 4 → ℝ :=
  (remaining F x * (pivot F x)⁻¹) *ᵥ Fin.append u (fun k => S (sliceI k) (sliceJ k)) -
    (fun i => S i 3)

def symGradient (X : Field) (x : E) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (directional (X i) j x + directional (X j) i x)/2

def reducedOperator (F : E → W) (X : Field) (x : E) : Fin 4 → ℝ :=
  reducedRows F x (fun i => X i x) (symGradient X x)

def reducedForcing (F : E → W) (a : E → ℝ) (H : Tensor) (x : E) : Fin 4 → ℝ :=
  reducedRows F x 0 (fun i j => H x i j / (2 * a x))

/-- Solving these four equations is exactly the geometric compatibility condition. -/
theorem compatible_iff_reduced (F : E → W) (X : Field) (a : E → ℝ) (H : Tensor) (Ω : Set E) :
    compatible F X a H Ω ↔ ∀ x ∈ Ω, reducedOperator F X x = reducedForcing F a H x := by
  have split (x : E) : pivotSource X a H x =
      (Fin.append (fun i => X i x) (fun k => symGradient X x (sliceI k) (sliceJ k))) -
      (Fin.append (0 : Fin 4 → ℝ) (fun k => H x (sliceI k) (sliceJ k)/(2*a x))) := by
    funext k
    refine Fin.addCases (m:=4) (n:=6) (fun i => ?_) (fun j => ?_) k
    · simp [pivotSource]
    · simp [pivotSource, secondSource, symGradient]
  have splitRest (x : E) : restSource X a H x =
      (fun i => symGradient X x i 3) - (fun i => H x i 3/(2*a x)) := rfl
  unfold compatible reducedOperator reducedForcing reducedRows
  simp_rw [split, Matrix.mulVec_sub, splitRest]
  constructor <;> intro h x hx <;> funext i <;>
    have e := congrFun (h x hx) i <;> simp only [Pi.sub_apply] at e ⊢ <;> linarith

/-- Symbol computed in the ten-row geometric chart of the *current* background. -/
def reducedSymbol (F : E → W) (x : E) (ξ v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  reducedRows F x 0 (fun i j => (v i * ξ j + v j * ξ i)/2)

theorem reducedRows_add (F : E → W) (x : E) (u v : Fin 4 → ℝ)
    (S T : Matrix (Fin 4) (Fin 4) ℝ) :
    reducedRows F x (u+v) (S+T) = reducedRows F x u S + reducedRows F x v T := by
  have eqn : Fin.append (u+v) (fun k => (S+T) (sliceI k) (sliceJ k)) =
      Fin.append u (fun k => S (sliceI k) (sliceJ k)) +
      Fin.append v (fun k => T (sliceI k) (sliceJ k)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  simp only [reducedRows, eqn, Matrix.mulVec_add]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.add_apply]
  ring

theorem reducedRows_smul (F : E → W) (x : E) (t : ℝ) (u : Fin 4 → ℝ)
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    reducedRows F x (t • u) (t • S) = t • reducedRows F x u S := by
  have eqn : Fin.append (t • u) (fun k => (t • S) (sliceI k) (sliceJ k)) =
      t • Fin.append u (fun k => S (sliceI k) (sliceJ k)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  simp only [reducedRows, eqn, Matrix.mulVec_smul, smul_sub]
  rfl

/-- Multiplication by a cutoff commutes with the moving operator up to precisely its
principal symbol evaluated on the gradient of the cutoff. No derivative of the background
is introduced by this commutator. -/
theorem reducedOperator_mul (F : E → W) (X : Field) (χ : E → ℝ) (x : E)
    (hx : ∀ i, DifferentiableAt ℝ (X i) x) (hχ : DifferentiableAt ℝ χ x) :
    reducedOperator F (fun i y => χ y * X i y) x =
      χ x • reducedOperator F X x +
        reducedSymbol F x (fun i => directional χ i x) (fun i => X i x) := by
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (X i x * directional χ j x + X j x * directional χ i x)/2
  have jet : symGradient (fun i y => χ y * X i y) x = χ x • symGradient X x + S := by
    funext i j
    simp [symGradient, directional, fderiv_mul hχ (hx _), S]
    ring
  unfold reducedOperator
  rw [jet]
  have val : (fun i => χ x * X i x) = χ x • (fun i => X i x) + (0 : Fin 4 → ℝ) := by simp; rfl
  rw [val, reducedRows_add, reducedRows_smul]
  rfl

/-- The principal symbol acts linearly on the four amplitudes. -/
def principalMap (F : E → W) (x : E) (ξ : E) : E →ₗ[ℝ] E where
  toFun := reducedSymbol F x ξ
  map_add' u v := by
    let S (w : E) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (w i * ξ j + w j * ξ i)/2
    have e : S (u+v) = S u + S v := by ext i j; simp [S]; ring
    change reducedRows F x 0 (S (u+v)) = _
    rw [e]
    simpa [reducedSymbol, S] using reducedRows_add F x 0 0 (S u) (S v)
  map_smul' t v := by
    let S (w : E) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (w i * ξ j + w j * ξ i)/2
    have e : S (t • v) = t • S v := by ext i j; simp [S]; ring
    change reducedRows F x 0 (S (t • v)) = _
    rw [e]
    simpa [reducedSymbol, S] using reducedRows_smul F x t 0 (S v)

/-- The moving coefficients of the principal part, with the two spatial indices explicit. -/
def principalCoefficient (F : E → W) (x : E) (l i j : Fin 4) : ℝ :=
  reducedSymbol F x (axis j) (axis i) l

theorem reducedSymbol_swap (F : E → W) (x ξ v : E) :
    reducedSymbol F x ξ v = reducedSymbol F x v ξ := by
  unfold reducedSymbol
  apply congrArg (reducedRows F x 0)
  funext i j
  ring

theorem principalCoefficient_symm (F : E → W) (x : E) (l i j : Fin 4) :
    principalCoefficient F x l i j = principalCoefficient F x l j i :=
  congrFun (reducedSymbol_swap F x (axis j) (axis i)) l

private theorem basis_expansion (v : E) : v = ∑ i : Fin 4, v i • axis i := by
  ext k
  simp [axis, Finset.sum_apply, Pi.single_apply]

private theorem principal_basis (F : E → W) (x ξ v : E) (l : Fin 4) :
    reducedSymbol F x ξ v l = ∑ i, v i * reducedSymbol F x ξ (axis i) l := by
  change principalMap F x ξ v l = _
  conv_lhs => rw [basis_expansion v]
  simp [map_sum, Finset.sum_apply, principalMap]

/-- In each background the geometric symbol is exactly the contraction of four symmetric
coefficient matrices with the covector and amplitude, in the coordinates of the actual PDE. -/
theorem reducedSymbol_coefficients (F : E → W) (x ξ v : E) (l : Fin 4) :
    reducedSymbol F x ξ v l = ∑ i, ∑ j, principalCoefficient F x l i j * ξ j * v i := by
  rw [principal_basis F x ξ v l]
  apply Finset.sum_congr rfl
  intro i _
  rw [congrFun (reducedSymbol_swap F x ξ (axis i)) l, principal_basis F x (axis i) ξ l,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun (reducedSymbol_swap F x (axis i) (axis j)) l]
  unfold principalCoefficient
  ring

end
end Schlafli.FourDimReconstruction
