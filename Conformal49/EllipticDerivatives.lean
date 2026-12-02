import Conformal49.EllipticSymbol
import Schlafli.FourHamiltonSpeed

/-! Frequency derivatives of the elliptic inverse have the exact homogeneity
of a symbol of order minus one on every nonsingular ray. -/
namespace Conformal49.EllipticSymbol
open Matrix Set Filter Schlafli Schlafli.FourSymbolStability
open Schlafli.FourDimReconstruction (ord)
open scoped Topology
noncomputable section

abbrev Values := Fin 4 → Fin 4 → ℝ

def inverseEntries (a : Coeff) (ξ : X) : Values := entries (orderMinusOne a ξ)

private def regular (a : Coeff) : Set X := {ξ | polynomial (a,ξ) ≠ 0}

private theorem regular_open (a : Coeff) : IsOpen (regular a) :=
  isOpen_ne.preimage (polynomial_smooth.continuous.comp (continuous_const.prodMk continuous_id))

private theorem inverse_smooth (a : Coeff) : ContDiffOn ℝ ord (inverseEntries a) (regular a) := by
  have pe (i j : Fin 4) : ContDiffOn ℝ ord (fun ξ : X => pencil a ξ i j) (regular a) := by
    apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul (contDiff_apply ℝ ℝ k).contDiffOn
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr
    fun j => PivotRegularity.inverse_entry_on (pencil a) pe (fun _ h => h) i j

private theorem derivative_scaling (a : Coeff) {ξ : X} (reg : ξ ∈ regular a) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    t^n • iteratedFDeriv ℝ n (inverseEntries a) (t • ξ) =
      t⁻¹ • iteratedFDeriv ℝ n (inverseEntries a) ξ := by
  let S := t • ContinuousLinearMap.id ℝ X
  let R := t⁻¹ • ContinuousLinearMap.id ℝ Values
  have law : inverseEntries a ∘ S = R ∘ inverseEntries a := by
    funext y
    change entries (orderMinusOne a (t • y)) = t⁻¹ • entries (orderMinusOne a y)
    rw [inverse_homogeneous a y ht]
    rfl
  have scaled : S ξ ∈ regular a := by
    change polynomial (a,t • ξ) ≠ 0
    rw [FourHamiltonSpeed.radial_polynomial]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') reg
  have smooth := inverse_smooth a
  have op := regular_open a
  have hN : (n : WithTop ℕ∞) ≤ ord := WithTop.coe_le_coe.mpr le_top
  have od := op.preimage S.continuous
  have ld := S.iteratedFDerivWithin_comp_right smooth op.uniqueDiffOn od.uniqueDiffOn scaled hN
  rw [iteratedFDerivWithin_of_isOpen n od scaled,iteratedFDerivWithin_of_isOpen n op scaled] at ld
  have rd := R.iteratedFDeriv_comp_left (smooth.contDiffAt (op.mem_nhds reg)) hN
  have eql := congrArg (fun f : X → Values => iteratedFDeriv ℝ n f ξ) law
  change iteratedFDeriv ℝ n (inverseEntries a ∘ S) ξ = iteratedFDeriv ℝ n (R ∘ inverseEntries a) ξ at eql
  rw [ld,rd] at eql
  ext1 v
  let D := iteratedFDeriv ℝ n (inverseEntries a) (t • ξ)
  have val := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Values => A v) eql
  change D (fun i => t • v i) = t⁻¹ • (iteratedFDeriv ℝ n (inverseEntries a) ξ) v at val
  have mul := D.toMultilinearMap.map_smul_univ (fun _ : Fin n => t) v
  change (t^n) • D v = _
  exact (by simpa using mul.symm : (t^n) • D v = D (fun i => t • v i)).trans val

/-- Exact decay at every order for the actual inverse entries, with the
operator norm of the n-linear frequency derivative. -/
theorem frequency_derivatives (a : Coeff) {ξ : X} (reg : polynomial (a,ξ) ≠ 0)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (inverseEntries a) (t • ξ)‖ =
      ‖iteratedFDeriv ℝ n (inverseEntries a) ξ‖ / t^(n+1) := by
  have equality : ‖(t ^ n) • iteratedFDeriv ℝ n (inverseEntries a) (t • ξ)‖ =
      ‖t⁻¹ • iteratedFDeriv ℝ n (inverseEntries a) ξ‖ := congrArg norm (derivative_scaling a reg ht n)
  have leftN := norm_smul (t^n) (iteratedFDeriv ℝ n (inverseEntries a) (t • ξ))
  have rightN := norm_smul t⁻¹ (iteratedFDeriv ℝ n (inverseEntries a) ξ)
  have norms := leftN.symm.trans (equality.trans rightN)
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.le n),abs_of_pos (inv_pos.mpr ht)] at norms
  apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
  calc
    _ = t * (t^n * ‖iteratedFDeriv ℝ n (inverseEntries a) (t • ξ)‖) := by rw [pow_succ]; ring
    _ = _ := by rw [norms,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]

private def joint (z : Coeff × X) : Values := inverseEntries z.1 z.2
private def jointRegular : Set (Coeff × X) := {z | polynomial z ≠ 0}

private theorem open_joint : IsOpen jointRegular := isOpen_ne.preimage polynomial_smooth.continuous

private theorem smooth_joint : ContDiffOn ℝ ord joint jointRegular := by
  have pe (i j : Fin 4) : ContDiffOn ℝ ord (fun z : Coeff × X => pencil z.1 z.2 i j) jointRegular := by
    apply ContDiffOn.sum
    intro k _
    have ca : ContDiff ℝ ord (fun z : Coeff × X => z.1 i j k) :=
      (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 4 → ℝ) j).comp
        ((contDiff_apply ℝ (Fin 4 → Fin 4 → ℝ) i).comp contDiff_fst))
    exact ca.contDiffOn.mul ((contDiff_apply ℝ ℝ k).comp contDiff_snd).contDiffOn
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    PivotRegularity.inverse_entry_on (fun z : Coeff × X => pencil z.1 z.2) pe (fun _ h => h) i j

private def liftFrequency : X →L[ℝ] (Coeff × X) :=
  (0 : X →L[ℝ] Coeff).prod (ContinuousLinearMap.id ℝ X)

private theorem slice_bound (z : Coeff × X) (hz : z ∈ jointRegular) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (inverseEntries z.1) z.2‖ ≤
      ‖iteratedFDeriv ℝ n joint z‖ * ‖liftFrequency‖ ^ n := by
  let c : Coeff × X := (z.1,0)
  let shift := fun w : Coeff × X => c + w
  let U := shift ⁻¹' jointRegular
  have sh : ContDiff ℝ ord shift := contDiff_const.add contDiff_id
  have os : IsOpen U := open_joint.preimage sh.continuous
  have closed : ContDiffOn ℝ ord (fun w => joint (c+w)) U :=
    smooth_joint.comp sh.contDiffOn (fun _ h => h)
  have point : c + liftFrequency z.2 = z := by simp [c,liftFrequency]
  have mem : liftFrequency z.2 ∈ U := by
    change c + liftFrequency z.2 ∈ jointRegular
    rwa [point]
  have od := os.preimage liftFrequency.continuous
  have der := liftFrequency.iteratedFDerivWithin_comp_right closed os.uniqueDiffOn od.uniqueDiffOn mem
    (i := n) (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedFDerivWithin_of_isOpen n od mem, iteratedFDerivWithin_of_isOpen n os mem,
    iteratedFDeriv_comp_add_left,point] at der
  have fn : (fun w => joint (c+w)) ∘ liftFrequency = inverseEntries z.1 := by
    funext ξ
    change joint (c + liftFrequency ξ) = _
    simp [c,liftFrequency,joint]
  rw [fn] at der
  rw [der]
  simpa using (iteratedFDeriv ℝ n joint z).norm_compContinuousLinearMap_le (fun _ => liftFrequency)

private theorem coefficient_patch (a : Coeff) {K : Set X} (hc : IsCompact K)
    (reg : ∀ ξ ∈ K, polynomial (a,ξ) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∃ C : ℕ → ℝ, ∀ b ∈ Metric.ball a d, ∀ ξ ∈ K,
      polynomial (b,ξ) ≠ 0 ∧ ∀ n, ‖iteratedFDeriv ℝ n (inverseEntries b) ξ‖ ≤ C n := by
  have eventuallyReg : ∀ᶠ b in 𝓝 a, ∀ ξ ∈ K, polynomial (b,ξ) ≠ 0 := by
    apply hc.eventually_forall_of_forall_eventually
    intro ξ hx
    exact open_joint.mem_nhds (reg ξ hx)
  obtain ⟨s,hs,cover⟩ := Metric.mem_nhds_iff.mp eventuallyReg
  let Z := Metric.closedBall a (s/2) ×ˢ K
  have compact : IsCompact Z := (isCompact_closedBall _ _).prod hc
  have safe : Z ⊆ jointRegular := fun _ hw =>
    cover (Metric.closedBall_subset_ball (half_lt_self hs) hw.1) _ hw.2
  have orderBound (n : ℕ) : ∃ M : ℝ, ∀ z ∈ Z, ‖iteratedFDeriv ℝ n joint z‖ ≤ M := by
    have cont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n joint z‖) Z := by
      intro z hz
      have sj := smooth_joint.contDiffAt (open_joint.mem_nhds (safe hz))
      exact (sj.iteratedFDeriv_right (i:=n) (m:=0) (by rw [zero_add]; exact WithTop.coe_le_coe.mpr le_top)).continuousAt.norm.continuousWithinAt
    obtain ⟨M,hM⟩ := compact.bddAbove_image cont
    exact ⟨M,fun _ hz => hM (mem_image_of_mem _ hz)⟩
  choose C hC using orderBound
  refine ⟨s/2, half_pos hs,fun n => C n * ‖liftFrequency‖^n,?_⟩
  intro b hb ξ hξ
  have hz : (b,ξ) ∈ Z := ⟨Metric.ball_subset_closedBall hb,hξ⟩
  refine ⟨safe hz, fun n => (slice_bound _ (safe hz) n).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hC n _ hz) (pow_nonneg (norm_nonneg _) _)

/-- All frequency derivatives satisfy the order minus one bounds on one
spatial ball, with one common tolerance for all smooth backgrounds and all orders. -/
theorem uniform_frequency_derivatives {O F a} (h : ReferenceFourOriginal.Reference O F a)
    {K : Set X} (hc : IsCompact K)
    (reg : ∀ ξ ∈ K, polynomial (FourDimReconstruction.principalCoefficient (ReferenceOperator.inChart F) 0, ξ) ≠ 0) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:X) r ⊆ ReferenceOperator.splitChart ⁻¹' O ∧
      ∃ C : ℕ → ℝ, ∀ (G : X → FourDimReconstruction.W) (x : X), x ∈ Metric.ball (0:X) r →
        dist (ReferenceNeighborhood.jet G x) (ReferenceNeighborhood.jet (ReferenceOperator.inChart F) x) < ε →
        ∀ ξ ∈ K, ∀ (t : ℝ), 0 < t → ∀ n : ℕ,
          ‖iteratedFDeriv ℝ n (inverseEntries (FourDimReconstruction.principalCoefficient G x)) (t • ξ)‖ ≤
            C n / t^(n+1) := by
  obtain ⟨d,hd,C,unif⟩ := coefficient_patch _ hc reg
  obtain ⟨r,ε,hr,he,dom,near⟩ := ReferenceNeighborhood.coefficients_on_fixed_ball h (Metric.ball_mem_nhds _ hd)
  refine ⟨r,ε,hr,he,dom,C,?_⟩
  intro G x hx close ξ hξ t ht n
  obtain ⟨nz,bound⟩ := unif _ (near G x hx close) ξ hξ
  rw [frequency_derivatives _ nz ht n]
  exact div_le_div_of_nonneg_right (bound n) (pow_nonneg ht.le _)

end
end Conformal49.EllipticSymbol

