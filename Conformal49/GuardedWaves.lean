import Conformal49.GuardedOperations
import Conformal49.OscillatoryEstimates
import Conformal49.WaveTail

/-! Separate the radial frequency r from the background scale P. The low
derivatives of order d can be charged to r; each subsequent derivative
costs at most P+r. This distinction survives the cofactor differentiation. -/
namespace Conformal49.GuardedWaves
open Set Filter GuardedFamilies OscillatoryEstimates
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000
variable {ι X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Order (b : Budget ι) (U : ι → Set X) (m : ℕ) (f : ι → ℝ → X → Y) : Prop where
  smooth : ∀ i r, 1 ≤ r → ContDiffOn ℝ ∞ (f i r) (U i)
  growth : ∃ l : ℕ, ∀ d n (S : Set ι) (P : ι → ℝ) (_ : ∀ i, 1 ≤ P i), b.test S P (d+l) (n+l) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, ∀ r ≥ 1, ∀ x ∈ U i,
      ‖iteratedFDeriv ℝ n (f i r) x‖ ≤ C*r^(m+d)*(P i+r)^(n-d)

namespace Order
variable {b : Budget ι} {U : ι → Set X} {m : ℕ} {f g : ι → ℝ → X → Y}

theorem finite (p : Order b U m f) : ∃ l : ℕ, ∀ d n (S : Set ι) (P : ι → ℝ) (_ : ∀ i, 1 ≤ P i),
    b.test S P (d+l) (n+l) → ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, ∀ r ≥ 1, ∀ j ≤ n, ∀ x ∈ U i,
      ‖iteratedFDeriv ℝ j (f i r) x‖ ≤ C*r^(m+d)*(P i+r)^(j-d) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨l,?_⟩
  intro d n S P p1 test
  choose A an cap using fun j => run d (min n j) S P p1 (b.weaken p1 le_rfl (Nat.add_le_add_right (min_le_left ..) _) test)
  let C := ∑ j ∈ Finset.range (n+1), A j
  refine ⟨C,Finset.sum_nonneg (fun j _ => an j),?_⟩
  intro i hi r hr j hj x hx
  have qn := zero_le_one.trans (p1 i)
  have rn := zero_le_one.trans hr
  have e := cap j i hi r hr x hx
  rw [min_eq_right hj] at e
  have ac : A j ≤ C := Finset.single_le_sum (fun j _ => an j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ac (pow_nonneg rn _)) (pow_nonneg (add_nonneg qn rn) _))

theorem congr_on (p : Order b U m f) (uo : ∀ i, IsOpen (U i))
    (eqn : ∀ i r, 1 ≤ r → EqOn (g i r) (f i r) (U i)) : Order b U m g := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i r hr => (p.smooth i r hr).congr (eqn i r hr),l,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,cap⟩ := run d n S P p1 test
  refine ⟨A,an,?_⟩
  intro i hi r hr x hx
  have e := (eqn i r hr).iteratedFDerivWithin (𝕜 := ℝ) n hx
  simp only [iteratedFDerivWithin_of_isOpen _ (uo i) hx] at e
  rw [e]; exact cap i hi r hr x hx

theorem promote (p : Order b U m f) {t : ℕ} (mt : m ≤ t) : Order b U t f := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨p.smooth,l,?_⟩
  intro d n S P p1 test
  obtain ⟨C,cn,cap⟩ := run d n S P p1 test
  refine ⟨C,cn,?_⟩
  intro i hi r hr x hx
  exact (cap i hi r hr x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.add_le_add_right mt _)) cn)
    (pow_nonneg (add_nonneg (zero_le_one.trans (p1 i)) (zero_le_one.trans hr)) _))

theorem fixed {a : ι → X → Y} (p : Estimates b U a) : Order b U 0 (fun i _ => a i) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i _ _ => p.smooth i,l,?_⟩
  intro d n S P p1 test
  obtain ⟨C,cn,cap⟩ := run d n S P p1 test
  refine ⟨C,cn,?_⟩
  intro i hi r hr x hx
  have qn := zero_le_one.trans (p1 i)
  have rn := zero_le_one.trans hr
  exact (cap i hi x hx).trans (mul_le_mul (le_mul_of_one_le_right cn (one_le_pow₀ hr))
    (pow_le_pow_left₀ qn (le_add_of_nonneg_right rn) _) (pow_nonneg qn _) (mul_nonneg cn (pow_nonneg rn _)))

theorem derivative (p : Order b U m f) (uo : ∀ i, IsOpen (U i)) :
    Order b U (m+1) (fun i r => fderiv ℝ (f i r)) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i r hr => (p.smooth i r hr).fderiv_of_isOpen (uo i) (m := (∞ : WithTop ℕ∞)) (by simp),l+1,?_⟩
  intro d n S P p1 test
  obtain ⟨C,cn,cap⟩ := run (d+1) (n+1) S P p1 (b.weaken p1 (by omega) (by omega) test)
  refine ⟨C,cn,?_⟩
  intro i hi r hr x hx
  rw [norm_iteratedFDeriv_fderiv]
  simpa only [Nat.add_sub_add_right,show m+(d+1) = m+1+d by omega] using cap i hi r hr x hx

theorem add (p : Order b U m f) (q : Order b U m g) (uo : ∀ i, IsOpen (U i)) :
    Order b U m (fun i r x => f i r x + g i r x) := by
  obtain ⟨l,run⟩ := p.growth
  obtain ⟨l',run'⟩ := q.growth
  refine ⟨fun i r hr => (p.smooth i r hr).add (q.smooth i r hr),max l l',?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,fa⟩ := run d n S P p1 (b.weaken p1 (by omega) (by omega) test)
  obtain ⟨B,bn,fb⟩ := run' d n S P p1 (b.weaken p1 (by omega) (by omega) test)
  refine ⟨A+B,add_nonneg an bn,?_⟩
  intro i hi r hr x hx
  have ns : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_add_apply' (((p.smooth i r hr).contDiffAt ((uo i).mem_nhds hx)).of_le ns)
    (((q.smooth i r hr).contDiffAt ((uo i).mem_nhds hx)).of_le ns)]
  exact (norm_add_le ..).trans ((add_le_add (fa i hi r hr x hx) (fb i hi r hr x hx)).trans_eq (by ring))

theorem sum {κ : Type} (s : Finset κ) (h : κ → ι → ℝ → X → Y) (uo : ∀ i, IsOpen (U i))
    (each : ∀ j ∈ s, Order b U m (h j)) : Order b U m (fun i r x => ∑ j ∈ s, h j i r x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using ((fixed (Estimates.constant (b := b) (0:Y) U)).promote (Nat.zero_le m))
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (each a (Finset.mem_insert_self ..)).add (ih (fun j hj => each j (Finset.mem_insert_of_mem hj))) uo

theorem oscillation {S : ι → X → ℝ} (a : Estimates b U S) (uo : ∀ i, IsOpen (U i)) :
    Order b U 0 (fun i r => OscillatoryEstimates.oscillation r ∘ S i) := by
  have smooth (r : ℝ) : ContDiff ℝ ∞ (OscillatoryEstimates.oscillation r) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  obtain ⟨l,run⟩ := a.finite
  refine ⟨fun i r _ => (smooth r).comp_contDiffOn (a.smooth i),l+1,?_⟩
  intro d n set P p1 test
  obtain ⟨B,bn,cap⟩ := run (max 1 d) n set P p1 (b.weaken p1 (by omega) (by omega) test)
  let C := GuardedComposition.constant (fun _ => 1) (fun _ => B) n
  refine ⟨C,GuardedComposition.constant_nonneg (fun _ => zero_le_one) (fun _ => bn) n,?_⟩
  intro i hi r hr x hx
  have pn := zero_le_one.trans (p1 i)
  have rn := zero_le_one.trans hr
  let H := P i+r
  have qH : P i ≤ H := le_add_of_nonneg_right rn
  have rH : r ≤ H := le_add_of_nonneg_left pn
  have outer (k : ℕ) : r^k ≤ r^d*H^(k-d) := by
    by_cases kd : k ≤ d
    · simpa only [Nat.sub_eq_zero_of_le kd,pow_zero,mul_one] using pow_le_pow_right₀ hr kd
    · have kd' : k = d+(k-d) := by omega
      calc
        r^k = r^d*r^(k-d) := by rw [← pow_add,← kd']
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rn rH _) (pow_nonneg rn _)
  have got := GuardedComposition.at_point (smooth r).contDiffAt ((a.smooth i).contDiffAt ((uo i).mem_nhds hx))
    n d ((p1 i).trans qH) (A := fun _ => r^d) (B := fun _ => B) (fun _ => pow_nonneg rn _) (fun _ => bn)
    (fun k _ => (oscillator_jets rn k (S i x)).le.trans (outer k)) (fun k hk => (cap i hi k hk x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn qH _) bn))
  have factor : GuardedComposition.constant (fun _ => r^d) (fun _ => B) n = r^d*C := by
    simp only [C,GuardedComposition.constant,Finset.mul_sum,one_mul]
  simpa only [factor,Nat.zero_add,mul_comm (r^d) C] using got

end Order
end
end Conformal49.GuardedWaves
