import Conformal49.GuardedWaves
import Conformal49.RadialEstimates

/-! Operations on waves with a separate background and radial scale.
Fixed coefficient multiplication preserves the radial order. -/
namespace Conformal49.GuardedWaves.Order
open Set Filter GuardedFamilies OscillatoryEstimates
open scoped Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 900000
variable {ι X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] {b : Budget ι} {U : ι → Set X} {m : ℕ}

theorem bilinear_fixed {a : ι → X → Y} {f : ι → ℝ → X → Z} (p : Estimates b U a) (q : Order b U m f)
    (uo : ∀ i, IsOpen (U i)) (L : Y →L[ℝ] Z →L[ℝ] W) : Order b U m (fun i r x => L (a i x) (f i r x)) := by
  obtain ⟨l,li⟩ := p.finite
  obtain ⟨h,hrun⟩ := q.finite
  refine ⟨fun i r hr => L.isBoundedBilinearMap.contDiff.comp_contDiffOn ((p.smooth i).prodMk (q.smooth i r hr)),max l h,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,fax⟩ := li d n S P p1 (b.weaken p1 (by omega) (by omega) test)
  obtain ⟨B,bn,gbx⟩ := hrun d n S P p1 (b.weaken p1 (by omega) (by omega) test)
  let K (j : ℕ) := (n.choose j:ℝ)*A*B
  have kn (j : ℕ) : 0 ≤ K j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) an) bn
  refine ⟨‖L‖ * ∑ j ∈ Finset.range (n+1), K j,mul_nonneg L.opNorm_nonneg (Finset.sum_nonneg (fun j _ => kn j)),?_⟩
  intro i hi r hr x hx
  have rn := zero_le_one.trans hr
  have pn := zero_le_one.trans (p1 i)
  let H := P i+r
  have pH : P i ≤ H := le_add_of_nonneg_right rn
  have h1 := (p1 i).trans pH
  have hn := zero_le_one.trans h1
  have bd := L.norm_iteratedFDerivWithin_le_of_bilinear (p.smooth i) (q.smooth i r hr) (uo i).uniqueDiffOn hx (n := n)
    (WithTop.coe_le_coe.mpr le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ (uo i) hx] at bd
  apply bd.trans
  rw [mul_assoc ‖L‖,mul_assoc ‖L‖,Finset.sum_mul,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
  apply Finset.sum_le_sum
  intro j hj
  have jn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have order : (j-d)+((n-j)-d) ≤ n-d := by omega
  have jf := (fax i hi j jn x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn pH _) an)
  calc
    _ ≤ (n.choose j:ℝ)*(A*H^(j-d))*(B*r^(m+d)*H^((n-j)-d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left jf (Nat.cast_nonneg _)) (gbx i hi r hr _ (Nat.sub_le ..) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg an (pow_nonneg hn _)))
    _ = K j*r^(m+d)*H^((j-d)+((n-j)-d)) := by dsimp only [K]; rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 order) (mul_nonneg (kn j) (pow_nonneg rn _))

theorem pre_linear {V : ι → Set Y} {f : ι → ℝ → Y → Z} (p : Order b V m f) (vo : ∀ i, IsOpen (V i))
    (L : X →L[ℝ] Y) (maps : ∀ i, MapsTo L (U i) (V i)) : Order b U m (fun i r => (f i r) ∘ L) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i r hr => (p.smooth i r hr).comp L.contDiff.contDiffOn (maps i),l,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,cap⟩ := run d n S P p1 test
  refine ⟨A*‖L‖^n,mul_nonneg an (pow_nonneg L.opNorm_nonneg _),?_⟩
  intro i hi r hr x hx
  exact (InverseJetBounds.pull_linear (vo i) (p.smooth i r hr) L n (maps i hx)).trans
    ((mul_le_mul_of_nonneg_right (cap i hi r hr _ (maps i hx)) (pow_nonneg L.opNorm_nonneg _)).trans_eq (by ring))

theorem time_integral [ProperSpace X] [FiniteDimensional ℝ X] [CompleteSpace Y]
    {D : ι → Set (ℝ × X)} {f : ι → ℝ → ℝ × X → Y} (p : Order b D m f) (do' : ∀ i, IsOpen (D i))
    (uo : ∀ i, IsOpen (U i)) {T : ℝ} (line : ∀ i q, q ∈ U i → ∀ t ∈ uIcc 0 T, (t,q) ∈ D i) :
    Order b U m (fun i r => ParameterIntegral.integral T (f i r)) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i r hr x hx => (ParameterIntegral.local_data (do' i) (p.smooth i r hr) (line i x hx)).1.contDiffWithinAt,l,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,cap⟩ := run d n S P p1 test
  refine ⟨|T| * A,mul_nonneg (abs_nonneg _) an,?_⟩
  intro i hi r hr x hx
  have rn := zero_le_one.trans hr
  have qn := add_nonneg (zero_le_one.trans (p1 i)) rn
  have z := IntegralJets.norm_bound (do' i) (p.smooth i r hr) (uo i) (line i) n hx
    (C := A*r^(m+d)*(P i+r)^(n-d)) (mul_nonneg (mul_nonneg an (pow_nonneg rn _)) (pow_nonneg qn _))
    (fun t ht => cap i hi r hr (t,x) (line i x hx t ht))
  exact z.trans_eq (by ring)

theorem times_frequency {f : ι → ℝ → X → ℂ} (p : Order b U m f) (uo : ∀ i, IsOpen (U i)) :
    Order b U (m+1) (fun i r x => frequency r*f i r x) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i r hr => contDiffOn_const.mul (p.smooth i r hr),l,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,cap⟩ := run d n S P p1 test
  refine ⟨A,an,?_⟩
  intro i hi r hr x hx
  have bd := WaveTail.scaled_norm (((p.smooth i r hr).contDiffAt ((uo i).mem_nhds hx)).of_le
    (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ n (f i r) x) (frequency r)
  rw [norm_frequency (zero_le_one.trans hr)] at bd
  apply bd.trans ((mul_le_mul_of_nonneg_left (cap i hi r hr x hx) (zero_le_one.trans hr)).trans_eq ?_)
  rw [show m+1+d = (m+d)+1 by omega,pow_succ]; ring

theorem divide_frequency {f : ι → ℝ → X → ℂ} (m k : ℕ) (p : Order b U (m+k) f) (uo : ∀ i, IsOpen (U i)) :
    Order b U m (fun i r x => (frequency r ^ k)⁻¹*f i r x) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i r hr => contDiffOn_const.mul (p.smooth i r hr),l,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,cap⟩ := run d n S P p1 test
  refine ⟨A,an,?_⟩
  intro i hi r hr x hx
  have rp := zero_lt_one.trans_le hr
  have bd := WaveTail.scaled_norm (((p.smooth i r hr).contDiffAt ((uo i).mem_nhds hx)).of_le
    (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ n (f i r) x) ((frequency r^k)⁻¹)
  rw [norm_inv,norm_pow,norm_frequency rp.le] at bd
  apply bd.trans ((mul_le_mul_of_nonneg_left (cap i hi r hr x hx) (inv_nonneg.mpr (pow_nonneg rp.le _))).trans_eq ?_)
  rw [show m+k+d = (m+d)+k by omega,pow_add]; field_simp; ring

end
end Conformal49.GuardedWaves.Order
