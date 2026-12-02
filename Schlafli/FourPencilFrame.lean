import Schlafli.FourMovingPencil

/-! Uniform characteristic control permits a change of equation frame at the base point. -/
namespace Schlafli.FourSymbolStability
open Matrix Filter
open scoped Topology
noncomputable section

/-- Replacing the four equations by linear combinations changes the row frame. -/
def reframe (B : Matrix (Fin 4) (Fin 4) ℝ) (a : Coeff) : Coeff :=
  fun i j k => ∑ m, B i m * a m j k

theorem pencil_reframe (B : Matrix (Fin 4) (Fin 4) ℝ) (a : Coeff) (ξ : X) :
    pencil (reframe B a) ξ = B * pencil a ξ := by
  ext i j
  simp only [pencil, reframe, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The characteristic derivative in frequency scales by the determinant of the frame.
The frame can depend on the spatial point, which is held fixed in this derivative. -/
theorem gradient_reframe (B : Matrix (Fin 4) (Fin 4) ℝ) (a : Coeff) (ξ : X) :
    gradient (reframe B a, ξ) = B.det • gradient (a,ξ) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, gradient_eq, pencil_reframe, Matrix.det_mul,
    deriv_const_mul_field]

private theorem uniform_near_regular {Y : Type*} [TopologicalSpace Y] {y : Y}
    (a : Y → Coeff) (ha : ContinuousAt a y)
    {K : Set X} (hK : IsCompact K) (hn : K.Nonempty) (reg : ∀ ξ ∈ K, gradient (a y,ξ) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in 𝓝 y, ∀ ξ ∈ K, δ < ‖gradient (a v,ξ)‖ := by
  have cont : Continuous fun ξ : X => ‖gradient (a y,ξ)‖ :=
    gradient_continuous.norm.comp (continuous_const.prodMk continuous_id)
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hn cont.continuousOn
  have pos : 0 < ‖gradient (a y,m)‖ := norm_pos_iff.mpr (reg m hm)
  have near : ∀ᶠ b in 𝓝 (a y), ∀ ξ ∈ K, ‖gradient (a y,m)‖ / 2 < ‖gradient (b,ξ)‖ := by
    apply hK.eventually_forall_of_forall_eventually
    intro ξ hξ
    exact (isOpen_lt continuous_const gradient_continuous.norm).mem_nhds
      ((half_lt_self pos).trans_le (hmin hξ))
  exact ⟨_, half_pos pos, ha.tendsto.eventually near⟩

/-- A compact frequency set stays regular on one neighborhood in coefficient space. -/
theorem nearby_regular_pencils (a : Coeff) {K : Set X} (hK : IsCompact K) (hn : K.Nonempty)
    (reg : ∀ ξ ∈ K, gradient (a,ξ) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a, ∀ ξ ∈ K, δ < ‖gradient (b,ξ)‖ :=
  uniform_near_regular (y := a) id continuousAt_id hK hn reg

/-- One neighborhood works for all frequencies when the center uses any invertible row frame. -/
theorem uniform_for_framed_field {Y : Type*} [TopologicalSpace Y] {y : Y}
    (a : Y → Coeff) (ha : ContinuousAt a y) (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : B.det ≠ 0) (hb : a y = reframe B base)
    {K : Set X} (hK : IsCompact K) (hn : K.Nonempty) (hz : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ v in 𝓝 y, ∀ ξ ∈ K, δ < ‖gradient (a v,ξ)‖ := by
  apply uniform_near_regular a ha hK hn
  intro ξ hξ
  rw [hb, gradient_reframe]
  exact smul_ne_zero hB (base_gradient_ne_zero ξ (fun e => hz (e ▸ hξ)))

private def fiber (a : Coeff) : X → ℝ := fun ξ => polynomial (a,ξ)

private theorem fiber_diff (a : Coeff) (ξ : X) : DifferentiableAt ℝ (fiber a) ξ :=
  (polynomial_smooth.differentiable le_rfl (a,ξ)).comp ξ
    ((differentiableAt_const a).prodMk differentiableAt_id)

private theorem fiber_axis (a : Coeff) (ξ : X) (i : Fin 4) :
    fderiv ℝ (fiber a) ξ (unitVector i) = gradient (a,ξ) i := by
  have h := (polynomial_smooth.differentiable le_rfl (a,ξ)).hasFDerivAt.comp ξ
    ((hasFDerivAt_const a ξ).prodMk (hasFDerivAt_id ξ))
  rw [show fderiv ℝ (fiber a) ξ = _ from h.fderiv]
  simp [gradient]

private theorem fiber_zero (a : Coeff) (ξ : X) (h : gradient (a,ξ) = 0) :
    fderiv ℝ (fiber a) ξ = 0 := by
  ext v
  have expand : v = ∑ i : Fin 4, v i • unitVector i := by
    funext j
    simp [Finset.sum_apply, unitVector]
  conv_lhs => rw [expand]
  simp [map_sum, fiber_axis, h]

/-- An invertible linear change of frequency coordinates and a nonzero scalar
factor preserve regularity at every nonzero frequency of the reference quartic. -/
theorem regular_of_equivalent_determinant (a : Coeff) (e : X ≃L[ℝ] X) {d : ℝ} (hd : d ≠ 0)
    (equivDet : ∀ ξ, polynomial (a,ξ) = d * polynomial (base,e ξ))
    {ξ : X} (hn : ξ ≠ 0) : gradient (a,ξ) ≠ 0 := by
  intro hzero
  have hz := fiber_zero a ξ hzero
  have eqn : fiber a = fun t => d * fiber base (e t) := funext equivDet
  have chain := (fiber_diff base (e ξ)).hasFDerivAt.comp ξ e.toContinuousLinearMap.hasFDerivAt
  have hdif := chain.const_mul d
  rw [eqn] at hz
  change fderiv ℝ (fun y => d * (fiber base ∘ e) y) ξ = 0 at hz
  rw [hdif.fderiv] at hz
  apply base_gradient_ne_zero (e ξ) (fun h => hn (e.injective (h.trans e.map_zero.symm)))
  funext i
  have he := congrArg (fun D : X →L[ℝ] ℝ => D (e.symm (unitVector i))) hz
  simpa [fiber_axis, hd] using he

/-- For the moving geometric PDE it suffices to identify the determinant at one
point, up to the frame factor and an invertible change of frequency coordinates. -/
theorem uniform_moving_characteristics {Ω : Set X} (op : IsOpen Ω) {p : X} (hp : p ∈ Ω)
    {F : X → FourDimReconstruction.W} (hf : ContDiffOn ℝ FourDimReconstruction.ord F Ω)
    (hinv : ∀ x ∈ Ω, (FourDimReconstruction.pivot F x).det ≠ 0)
    (e : X ≃L[ℝ] X) {d : ℝ} (hd : d ≠ 0)
    (center : ∀ ξ, polynomial (FourDimReconstruction.principalCoefficient F p,ξ) =
      d * polynomial (base,e ξ))
    {K : Set X} (hK : IsCompact K) (hn : K.Nonempty) (hz : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 p, ∀ ξ ∈ K,
      δ < ‖gradient (FourDimReconstruction.principalCoefficient F x,ξ)‖ := by
  apply uniform_near_regular _ ((FourDimReconstruction.moving_coefficients_smooth op hf hinv).continuousOn.continuousAt
    (op.mem_nhds hp)) hK hn
  intro ξ hξ
  exact regular_of_equivalent_determinant _ e hd center (fun h => hz (h ▸ hξ))

end
end Schlafli.FourSymbolStability
