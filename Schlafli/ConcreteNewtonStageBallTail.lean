import Schlafli.ConcreteNewtonStagePolynomial
import Schlafli.MetricInitialization

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit
open NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail MeasureTheory
noncomputable section

namespace JetGrowth
variable {I : Type*} {T : I → ℝ} {K : Set P} {a : ℕ}

/-- Actual finite-domain Sobolev gauge, a sum of L² norms of the full
Cartesian derivative tensors through order k (it dominates each coordinate
derivative). It is convenient for stating the bounded extension estimate. -/
def ballNorm (μ : Measure P) (K : Set P) (j : ℕ) (f : P → ℝ) :=
  ∑ k ∈ Finset.range (j+1), Real.sqrt (∫ x in K, ‖iteratedFDeriv ℝ k f x‖^2 ∂μ)

theorem ballGrowth (ht : ∀ i, 1 ≤ T i) (hk : IsCompact K)
    (μ : Measure P) [IsLocallyFiniteMeasure μ] {f : I → P → ℝ}
    (h : JetGrowth T K a f) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ballNorm μ K j (f i) ≤ C*(T i)^(j+a) := by
  choose A ha u using h.atOrder
  let V := Real.sqrt (μ.real K)
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  refine ⟨∑ k ∈ Finset.range (j+1), V*A k, Finset.sum_nonneg (fun k _ => mul_nonneg hv (ha k)),?_⟩
  intro i
  unfold ballNorm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hm
  have kk : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  let c := A k*(T i)^(k+a)
  have ti : 0 ≤ T i := zero_le_one.trans (ht i)
  have hc : 0 ≤ c := mul_nonneg (ha k) (pow_nonneg ti _)
  have integr := ((((h.smooth i k).continuous_iteratedFDeriv le_rfl).norm.pow 2
    ).continuousOn.integrableOn_compact (μ:=μ) hk)
  have ic : IntegrableOn (fun _ : P => c^2) K μ := continuousOn_const.integrableOn_compact hk
  have upper := setIntegral_mono_on integr ic hk.measurableSet (fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (u k i x hx) 2)
  rw [setIntegral_const,smul_eq_mul] at upper
  have root := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_mul (show 0 ≤ μ.real K from ENNReal.toReal_nonneg),Real.sqrt_sq hc] at root
  change _ ≤ V*c at root
  refine root.trans ?_
  change V*(A k*T i^(k+a)) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ht i) (Nat.add_le_add_right kk a)) (mul_nonneg hv (ha k))

/-- Arbitrary selected indices allow use before the bootstrap, restricted
to *only* the admissible states. The low guard is applied to the already
constructed partial sum, not to individual proposed inverse values. -/
theorem seededAmbient {θ : ℕ → ℝ} (mono : Monotone θ) (ht : ∀ n, 1 ≤ θ n)
    (idx : I → ℕ) (v : ℕ → Field) (ref : P → ℝ) (href : ∀ k : ℕ, ContDiff ℝ k ref)
    (hk : IsCompact K) (M : ℝ) (hm : 0 ≤ M)
    (guard : ∀ i, normAt 0 (ambient θ v (idx i+1)) ≤ M) :
    JetGrowth (fun i => θ (idx i)) K 3 (fun i x =>
      stage ref (fun k => realLift (θ k) (v k)) (idx i+1) x) := by
  have A : JetGrowth (fun i => θ (idx i)) K 3 (fun i x => (ambient θ v (idx i+1) (descend x)).re) := by
    have repr (i : I) := ambient_reproject mono v (idx i)
    refine ⟨fun i j => by rw [repr]; exact Complex.reCLM.contDiff.comp (lift_smooth _ _),fun j => ?_⟩
    refine ⟨125*‖omega‖^j*M,by positivity,fun i x _ => ?_⟩
    rw [repr]
    have bb := real_bernstein j _ (ht (idx i)) (ambient θ v (idx i+1)) x
    rw [banded_fixed (ambient_banded mono v (idx i))] at bb
    refine bb.trans ((mul_le_mul_of_nonneg_left (guard i) (by have := ht (idx i); positivity)).trans_eq ?_)
    ring
  have S := ((fixed (fun i => ht (idx i)) K hk (Set.Subset.rfl) ref href).weaken
    (fun i => ht (idx i)) (by decide : 0 ≤ 3)).add A
  simpa only [ambient_pullback,stage] using S

def multiNorm {J : Type*} [Fintype J] (μ : Measure P) (K : Set P) (j : ℕ) (f : J → P → ℝ) :=
  ∑ k, ballNorm μ K j (f k)

theorem multiGrowth {J : Type*} [Fintype J] (ht : ∀ i, 1 ≤ T i) (hk : IsCompact K)
    (μ : Measure P) [IsLocallyFiniteMeasure μ] {f : I → J → P → ℝ}
    (h : ∀ k, JetGrowth T K a (fun i => f i k)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, multiNorm μ K j (f i) ≤ C*(T i)^(j+a) := by
  choose A ha u using fun k => ballGrowth ht hk μ (h k) j
  refine ⟨∑ k, A k, Finset.sum_nonneg (fun k _ => ha k),fun i => ?_⟩
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => u k i

/-- If the residual and background have physical jet growth with losses
11 and 3, even the crude growing bound for the low residual is harmless.
The high-order estimate (L) plus bounded extension gives the required
uniform inverse tail, with loss 26 at b=4. -/
theorem inverseTailFromBall {J H : Type*} [Fintype J] [Fintype H] {θ : I → ℝ} (ht : ∀ i, 1 ≤ θ i) (hx : ∀ i, 1 ≤ T i)
    (adj : ∀ i, (θ i)^2=(T i)^3)
    (hk : IsCompact K) (μ : Measure P) [IsLocallyFiniteMeasure μ]
    (v : I → Field) (Z : I → J → P → ℝ) (E : I → H → P → ℝ)
    (z : ∀ k, JetGrowth T K 3 (fun i => Z i k)) (e : ∀ k, JetGrowth T K 11 (fun i => E i k))
    (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (smooth : ∀ i j, Summable (mass j (coeff (v i))))
    (tame : ∀ i j, 4 ≤ j → normAt j (v i) ≤ L j *
      (multiNorm μ K (j+1) (E i)+(1+multiNorm μ K (j+3) (Z i))*multiNorm μ K 4 (E i)))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, normAt 5 (v i - NewtonTorusSmoothing.smooth (θ i) (v i)) ≤ C/(θ i)^m := by
  let l := 3*m+52
  obtain ⟨A,hA,hE⟩ := multiGrowth hx hk μ e (5+l+1)
  obtain ⟨B,hB,hZ⟩ := multiGrowth hx hk μ z (5+l+3)
  obtain ⟨G,hG,hG₀⟩ := multiGrowth hx hk μ e 4
  let C := L (5+l)*(A+(1+B)*G)
  have hc : 0 ≤ C := by dsimp [C]; have := hL (5+l); positivity
  refine ⟨C,hc,fun i => ?_⟩
  apply single_tail (zero_le_one.trans (hx i)) (ht i) (adj i) 5 26 l m
    (by dsimp [l]; omega) (v i) hc (smooth i (5+l))
  have tpos : 0 ≤ T i := zero_le_one.trans (hx i)
  have p1 : 1 ≤ (T i)^(l+11) := one_le_pow₀ (hx i)
  have bz : 1+multiNorm μ K (5+l+3) (Z i) ≤ (1+B)*(T i)^(l+11) := by
    have bb := hZ i
    rw [show 5+l+3+3=l+11 by omega] at bb
    linarith
  have eg := hG₀ i
  have pe := mul_le_mul bz eg
    (show 0 ≤ multiNorm μ K 4 (E i) from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (by positivity)
  have lower : multiNorm μ K (5+l+1) (E i) ≤ A*(T i)^(l+26) := by
    exact (hE i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hx i) (by omega)) hA)
  refine (tame i (5+l) (by omega)).trans ((mul_le_mul_of_nonneg_left
    (add_le_add lower pe) (hL _)).trans_eq ?_)
  dsimp only [C]
  rw [show l+26=(l+11)+(4+11) by omega,pow_add]
  ring

end JetGrowth
#print axioms JetGrowth.inverseTailFromBall
end
end Schlafli.ConcreteNewtonStage


