import Conformal49.GuardedJets
import Conformal49.FiniteJetTuples
import Conformal49.FiniteJetProducts

/-! Frequency-weighted derivative bounds with a finite loss selected before
the output order and the scale. To estimate order n only n + loss input
derivatives are required. Domains and frequencies may vary with the index. -/
namespace Conformal49.GuardedFamilies
open Set Filter PhysicalJetBounds
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 700000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Only the selected indices are tested. This lets one take the whole set
of backgrounds with a prescribed finite input bound, separately at each order. -/
def Bound (S : Set ι) (P : ι → ℝ) (U : ι → Set X) (f : ι → X → Y) (d n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, ∀ x, x ∈ U i → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C*(P i)^(n-d)

def Through (S : Set ι) (P : ι → ℝ) (U : ι → Set X) (f : ι → X → Y) (d n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ S, GuardedJets.On (U i) (f i) d n (P i) C

theorem Through.weaken {S : Set ι} {P : ι → ℝ} {U : ι → Set X} {f : ι → X → Y} {d l n k : ℕ}
    (p : Through S P U f d n) (p1 : ∀ i, 1 ≤ P i) (ld : l ≤ d) (kn : k ≤ n) : Through S P U f l k := by
  obtain ⟨C,cn,cap⟩ := p
  refine ⟨C,cn,fun i hi j hj x hx => (cap i hi j (hj.trans kn) x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p1 i) (Nat.sub_le_sub_left ld _)) cn

structure Budget (ι : Type) where
  test : Set ι → (ι → ℝ) → ℕ → ℕ → Prop
  weaken : ∀ {S : Set ι} {P : ι → ℝ}, (∀ i, 1 ≤ P i) → ∀ {l d k n}, l ≤ d → k ≤ n → test S P d n → test S P l k

def input (U : Set X) (G : ι → X → Y) : Budget ι where
  test S P d n := Through S P (fun _ => U) G d n
  weaken := fun {_ _} p1 {_ _ _ _} ld kn h => Through.weaken h p1 ld kn

structure Estimates (b : Budget ι) (U : ι → Set X) (f : ι → X → Y) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (U i)
  growth : ∃ loss : ℕ, ∀ d n (S : Set ι) (P : ι → ℝ) (_ : ∀ i, 1 ≤ P i),
    b.test S P (d+loss) (n+loss) → Bound S P U f d n

namespace Estimates
variable {b : Budget ι} {U : ι → Set X} {V : ι → Set Y} {f : ι → X → Y} {g : ι → X → Z}

/-- One constant for all orders through n, with precisely the same input loss. -/
theorem finite (p : Estimates b U f) : ∃ loss : ℕ, ∀ d n (S : Set ι) (P : ι → ℝ) (_ : ∀ i, 1 ≤ P i),
    b.test S P (d+loss) (n+loss) → Through S P U f d n := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨l,?_⟩
  intro d n S₀ P p1 test
  choose A an cap using fun j => run d (min n j) S₀ P p1 (b.weaken p1 le_rfl (Nat.add_le_add_right (min_le_left ..) _) test)
  let C := ∑ j ∈ Finset.range (n+1), A j
  refine ⟨C,Finset.sum_nonneg (fun j _ => an j),?_⟩
  intro i hi k hk x hx
  have e := cap k i hi x hx
  rw [min_eq_right hk] at e
  have ac : A k ≤ C := Finset.single_le_sum (fun j _ => an j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact e.trans (mul_le_mul_of_nonneg_right ac (pow_nonneg (zero_le_one.trans (p1 i)) _))

theorem restrict (p : Estimates b U f) {S : ι → Set X} (inc : ∀ i, S i ⊆ U i) : Estimates b S f := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i => (p.smooth i).mono (inc i),l,?_⟩
  intro d n S₀ P p1 test
  obtain ⟨A,an,cap⟩ := run d n S₀ P p1 test
  exact ⟨A,an,fun i hi x hx => cap i hi x (inc i hx)⟩

theorem congr_on (p : Estimates b U f) (uo : ∀ i, IsOpen (U i)) {v : ι → X → Y}
    (eqn : ∀ i, EqOn (v i) (f i) (U i)) : Estimates b U v := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i => (p.smooth i).congr (eqn i),l,?_⟩
  intro d n S₀ P p1 test
  obtain ⟨A,an,cap⟩ := run d n S₀ P p1 test
  refine ⟨A,an,?_⟩
  intro i hi x hx
  have e := (eqn i).iteratedFDerivWithin (𝕜 := ℝ) n hx
  simp only [iteratedFDerivWithin_of_isOpen _ (uo i) hx] at e
  rw [e]; exact cap i hi x hx

theorem constant (c : Y) (U : ι → Set X) : Estimates b U (fun _ _ => c) := by
  refine ⟨fun _ => contDiffOn_const,0,?_⟩
  intro d n S₀ P p1 _
  refine ⟨‖c‖,norm_nonneg _,?_⟩
  intro i _ x _
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedFDeriv_succ_const]
    simpa only [Pi.zero_apply,norm_zero] using mul_nonneg (norm_nonneg c) (pow_nonneg (zero_le_one.trans (p1 i)) (n+1-d))

theorem post (p : Estimates b U f) (uo : ∀ i, IsOpen (U i)) (L : Y →L[ℝ] Z) :
    Estimates b U (fun i => L ∘ f i) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i => L.contDiff.comp_contDiffOn (p.smooth i),l,?_⟩
  intro d n S₀ P p1 test
  obtain ⟨A,an,cap⟩ := run d n S₀ P p1 test
  refine ⟨‖L‖*A,mul_nonneg L.opNorm_nonneg an,?_⟩
  intro i hi x hx
  rw [L.iteratedFDeriv_comp_left ((p.smooth i).contDiffAt ((uo i).mem_nhds hx)) (WithTop.coe_le_coe.mpr le_top)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (cap i hi x hx) (norm_nonneg L)).trans_eq (mul_assoc ..).symm)

theorem deriv (p : Estimates b U f) (uo : ∀ i, IsOpen (U i)) :
    Estimates b U (fun i => fderiv ℝ (f i)) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i => (p.smooth i).fderiv_of_isOpen (uo i) (m := (∞ : WithTop ℕ∞)) (by simp),l+1,?_⟩
  intro d n S₀ P p1 test
  obtain ⟨A,an,cap⟩ := run (d+1) (n+1) S₀ P p1 (b.weaken p1 (by omega) (by omega) test)
  refine ⟨A,an,?_⟩
  intro i hi x hx
  rw [norm_iteratedFDeriv_fderiv]
  simpa only [Nat.add_sub_add_right] using cap i hi x hx

theorem pair (p : Estimates b U f) (q : Estimates b U g) (uo : ∀ i, IsOpen (U i)) :
    Estimates b U (fun i x => (f i x,g i x)) := by
  obtain ⟨l,run⟩ := p.finite
  obtain ⟨m,run₂⟩ := q.finite
  refine ⟨fun i => (p.smooth i).prodMk (q.smooth i),max l m,?_⟩
  intro d n S₀ P p1 test
  obtain ⟨A,an,fx⟩ := run d n S₀ P p1 (b.weaken p1 (by omega) (by omega) test)
  obtain ⟨B,bn,gx⟩ := run₂ d n S₀ P p1 (b.weaken p1 (by omega) (by omega) test)
  refine ⟨max A B,an.trans (le_max_left ..),?_⟩
  intro i hi x hx
  have pn := pow_nonneg (zero_le_one.trans (p1 i)) (n-d)
  have bound := FiniteJetTuples.pair (uo i) (p.smooth i) (q.smooth i) n (mul_nonneg an pn)
    (GuardedJets.plain (fx i hi) (p1 i) an le_rfl) (GuardedJets.plain (gx i hi) (p1 i) bn le_rfl) n le_rfl x hx
  simpa only [max_mul_of_nonneg _ _ pn] using bound

theorem compose {v : ι → Y → Z} (q : Estimates b V v) (p : Estimates b U f)
    (uo : ∀ i, IsOpen (U i)) (vo : ∀ i, IsOpen (V i)) (sub : ∀ i, MapsTo (f i) (U i) (V i)) :
    Estimates b U (fun i => v i ∘ f i) := by
  obtain ⟨l,run⟩ := q.finite
  obtain ⟨m,run₂⟩ := p.finite
  refine ⟨fun i => (q.smooth i).comp (p.smooth i) (sub i),max l (m+1),?_⟩
  intro d n S₀ P p1 test
  obtain ⟨A,an,outer⟩ := run d n S₀ P p1 (b.weaken p1 (by omega) (by omega) test)
  obtain ⟨B,bn,inner⟩ := run₂ (max 1 d) n S₀ P p1 (b.weaken p1 (by omega) (by omega) test)
  refine ⟨GuardedComposition.constant (fun _ => A) (fun _ => B) n,
    GuardedComposition.constant_nonneg (fun _ => an) (fun _ => bn) n,?_⟩
  intro i hi x hx
  exact GuardedComposition.at_point ((q.smooth i).contDiffAt ((vo i).mem_nhds (sub i hx)))
    ((p.smooth i).contDiffAt ((uo i).mem_nhds hx)) n d (p1 i) (fun _ => an) (fun _ => bn)
    (fun k hk => outer i hi k hk _ (sub i hx)) (fun k hk => inner i hi k hk x hx)

end Estimates
end
end Conformal49.GuardedFamilies
