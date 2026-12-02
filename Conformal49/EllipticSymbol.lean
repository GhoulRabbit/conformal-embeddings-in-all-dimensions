import Conformal49.ReferenceNeighborhood

/-! The inverse principal symbol away from the characteristic cone. -/
namespace Conformal49.EllipticSymbol
open Set Filter Matrix Schlafli Schlafli.FourSymbolStability
open Schlafli.FourDimReconstruction (E W principalCoefficient)
open ReferenceNeighborhood (jet)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open scoped Topology
noncomputable section

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- The norm used below is the maximum absolute entry. -/
def entries (A : Mat) : Fin 4 → Fin 4 → ℝ := fun i j => A i j

private theorem pencil_cont : Continuous (fun p : Coeff × X => pencil p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ fun k _ =>
    (((continuous_apply k).comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
      ((continuous_apply k).comp continuous_snd))

private theorem inv_cont {p : Coeff × X} (hp : polynomial p ≠ 0) :
    ContinuousAt (fun z : Coeff × X => ‖entries (pencil z.1 z.2)⁻¹‖) p := by
  have hi : ContinuousAt (fun z : Coeff × X => (pencil z.1 z.2)⁻¹) p :=
    (continuousAt_matrix_inv (pencil p.1 p.2) (by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun t => Ring.inverse_eq_inv t]
    exact continuousAt_inv₀ hp)).comp (f := fun z : Coeff × X => pencil z.1 z.2) (x := p) pencil_cont.continuousAt
  have he : Continuous (fun A : Mat => entries A) := continuous_id
  exact (he.continuousAt.comp hi).norm

private theorem inverse_near (a : Coeff) {K : Set X} (hc : IsCompact K)
    (reg : ∀ ξ ∈ K, polynomial (a,ξ) ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ b in 𝓝 a, ∀ ξ ∈ K, polynomial (b,ξ) ≠ 0 ∧ ‖entries (pencil b ξ)⁻¹‖ < M := by
  have cont : ContinuousOn (fun ξ => ‖entries (pencil a ξ)⁻¹‖) K :=
    fun ξ hx => ((inv_cont (reg ξ hx)).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨m,hm⟩ := hc.bddAbove_image cont
  let M := max m 0 + 1
  have gap : max m 0 < M := lt_add_one _
  refine ⟨M, (le_max_right _ _).trans_lt gap, ?_⟩
  apply hc.eventually_forall_of_forall_eventually
  intro ξ hx
  have nz : ∀ᶠ t : Coeff × X in 𝓝 (a,ξ), polynomial t ≠ 0 :=
    (isOpen_ne.preimage polynomial_smooth.continuous).mem_nhds (reg ξ hx)
  have size : ∀ᶠ t : Coeff × X in 𝓝 (a,ξ), ‖entries (pencil t.1 t.2)⁻¹‖ < M :=
    (inv_cont (reg ξ hx)).tendsto (Iio_mem_nhds (((hm (mem_image_of_mem _ hx)).trans (le_max_left _ _)).trans_lt gap))
  exact nz.and size

def orderMinusOne (a : Coeff) (ξ : X) : Mat := (pencil a ξ)⁻¹

private theorem dilate (a : Coeff) (ξ : X) (t : ℝ) : pencil a (t • ξ) = t • pencil a ξ := by
  ext i j
  simp only [pencil,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Homogeneity of the matrix inverse, including its totalized value at singular matrices. -/
theorem inverse_homogeneous (a : Coeff) (ξ : X) {t : ℝ} (ht : 0 < t) :
    orderMinusOne a (t • ξ) = t⁻¹ • orderMinusOne a ξ := by
  unfold orderMinusOne
  rw [dilate]
  by_cases h : IsUnit (pencil a ξ).det
  · letI : Invertible t := invertibleOfNonzero ht.ne'
    rw [Matrix.inv_smul _ _ h,invOf_eq_inv]
  · have bad : ¬ IsUnit (t • pencil a ξ).det := by
      rw [Matrix.det_smul]
      exact fun hu => h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ bad,Matrix.nonsing_inv_apply_not_isUnit _ h,smul_zero]

private theorem cone_bound {a : Coeff} {ξ : X} (reg : polynomial (a,ξ) ≠ 0)
    {M : ℝ} (hm : ‖entries (pencil a ξ)⁻¹‖ < M) {t : ℝ} (ht : 0 < t) :
    let A := pencil a (t • ξ)
    let B := orderMinusOne a (t • ξ)
    A * B = 1 ∧ B * A = 1 ∧ ‖entries B‖ < M / t := by
  dsimp only
  have good : IsUnit (pencil a (t • ξ)).det := by
    rw [dilate,Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ht.ne') reg)
  refine ⟨Matrix.mul_nonsing_inv _ good, Matrix.nonsing_inv_mul _ good, ?_⟩
  letI : Invertible t := invertibleOfNonzero ht.ne'
  rw [orderMinusOne,dilate, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr reg), invOf_eq_inv]
  change ‖t⁻¹ • entries (pencil a ξ)⁻¹‖ < M / t
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left hm (inv_pos.mpr ht)

/-- The physical ball and the background tolerance are chosen before the
frequency scale. On every positive dilation of a compact elliptic patch the
explicit matrix is a two-sided inverse, decaying as the inverse scale. -/
theorem inverse_on_geometric_cone {O F a} (h : Reference O F a) {K : Set X} (hc : IsCompact K)
    (reg : ∀ ξ ∈ K, polynomial (principalCoefficient (inChart F) 0,ξ) ≠ 0) :
    ∃ r ε M : ℝ, 0 < r ∧ 0 < ε ∧ 0 < M ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → dist (jet G x) (jet (inChart F) x) < ε →
        ∀ ξ ∈ K, ∀ t : ℝ, 0 < t →
          let A := pencil (principalCoefficient G x) (t • ξ)
          let B := orderMinusOne (principalCoefficient G x) (t • ξ)
          A * B = 1 ∧ B * A = 1 ∧ ‖entries B‖ < M / t := by
  obtain ⟨M,hM,V⟩ := inverse_near _ hc reg
  obtain ⟨r,ε,hr,he,dom,control⟩ := ReferenceNeighborhood.coefficients_on_fixed_ball h V
  refine ⟨r,ε,M,hr,he,hM,dom,?_⟩
  intro G x hx close ξ hξ t ht
  have bound := control G x hx close ξ hξ
  exact cone_bound bound.1 bound.2 ht

/-- In particular there is a nonempty solid cone about the fourth coordinate
direction. Both its angular width and the spatial radius precede the choice of background. -/
theorem transverse_cone {O F a} (h : Reference O F a) :
    ∃ s r ε M : ℝ, 0 < s ∧ 0 < r ∧ 0 < ε ∧ 0 < M ∧ Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → dist (jet G x) (jet (inChart F) x) < ε →
        ∀ ξ ∈ Metric.closedBall (FourDimReconstruction.axis 3) s, ∀ t : ℝ, 0 < t →
          let A := pencil (principalCoefficient G x) (t • ξ)
          let B := orderMinusOne (principalCoefficient G x) (t • ξ)
          A * B = 1 ∧ B * A = 1 ∧ ‖entries B‖ < M / t := by
  let b := principalCoefficient (inChart F) 0
  let u := FourDimReconstruction.axis 3
  have good : polynomial (b,u) ≠ 0 :=
    ReferenceCharacteristics.transverse_determinant_ne_zero (inChart F) 0
  have cont : Continuous fun ξ : X => polynomial (b,ξ) :=
    polynomial_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp ((isOpen_ne.preimage cont).mem_nhds good)
  have reg : ∀ ξ ∈ Metric.closedBall u (d/2), polynomial (b,ξ) ≠ 0 :=
    fun _ hx => near (Metric.closedBall_subset_ball (half_lt_self hd) hx)
  obtain ⟨r,ε,M,hr,he,hM,dom,ok⟩ := inverse_on_geometric_cone h (isCompact_closedBall u (d/2)) reg
  exact ⟨d/2,r,ε,M,half_pos hd,hr,he,hM,dom,ok⟩

end
end Conformal49.EllipticSymbol

