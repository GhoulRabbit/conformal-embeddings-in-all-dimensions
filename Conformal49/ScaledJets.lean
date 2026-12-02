import Conformal49.GuardedTorus
import Mathlib.Data.Nat.Choose.Sum

/-! Derivative bounds homogeneous in the size of a perturbation. Products
split derivatives between their factors and keep exactly one scale power
per derivative. -/
namespace Conformal49.ScaledJets
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def On (U : Set X) (f : X → Y) (n : ℕ) (Q A : ℝ) :=
  ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k f x‖ ≤ A*Q^k

theorem mono {U : Set X} {f : X → Y} {n m : ℕ} {Q A B : ℝ} (p : On U f n Q A)
    (mn : m ≤ n) (qn : 0 ≤ Q) (ab : A ≤ B) : On U f m Q B := fun k hk x hx =>
  (p k (hk.trans mn) x hx).trans (mul_le_mul_of_nonneg_right ab (pow_nonneg qn _))

theorem plain {U : Set X} {f : X → Y} {n : ℕ} {Q A : ℝ} (p : On U f n Q A)
    (q1 : 1 ≤ Q) (an : 0 ≤ A) : JetsOn U f n (A*Q^n) := fun k hk x hx =>
  (p k hk x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 hk) an)

theorem post {U : Set X} (uo : IsOpen U) {f : X → Y} (sf : ContDiffOn ℝ ∞ f U) (L : Y →L[ℝ] Z)
    {n : ℕ} {Q A : ℝ} (p : On U f n Q A) : On U (L ∘ f) n Q (‖L‖*A) := by
  intro s hs x hx
  rw [L.iteratedFDeriv_comp_left (sf.contDiffAt (uo.mem_nhds hx)) (WithTop.coe_le_coe.mpr le_top)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (p s hs x hx) (L.opNorm_nonneg)).trans_eq (mul_assoc ..).symm)

theorem derivative {U : Set X} {f : X → Y} {n : ℕ} {Q A : ℝ} (p : On U f (n+1) Q A) :
    On U (fderiv ℝ f) n Q (A*Q) := by
  intro k hk x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact (p (k+1) (Nat.succ_le_succ hk) x hx).trans_eq (by rw [pow_succ]; ring)

theorem sub {U : Set X} (uo : IsOpen U) {f g : X → Y} (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U)
    {n : ℕ} {Q A B : ℝ} (q1 : 1 ≤ Q) (an : 0 ≤ A) (bn : 0 ≤ B) (p : On U f n Q A)
    (q : On U g n Q B) : On U (f-g) n Q (A+B) := by
  intro k hk x hx
  have a := plain (mono p hk (zero_le_one.trans q1) le_rfl) q1 an
  have b := plain (mono q hk (zero_le_one.trans q1) le_rfl) q1 bn
  simpa only [add_mul] using JetAlgebra.sub uo sf sg a b k le_rfl x hx

theorem sum {I : Type} [Fintype I] {U : Set X} (uo : IsOpen U) (f : I → X → Y)
    (sf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {n : ℕ} {Q : ℝ} (q1 : 1 ≤ Q) (A : I → ℝ)
    (an : ∀ i, 0 ≤ A i) (p : ∀ i, On U (f i) n Q (A i)) :
    On U (fun x => ∑ i, f i x) n Q (∑ i, A i) := by
  intro k hk x hx
  have b (i) := plain (mono (p i) hk (zero_le_one.trans q1) le_rfl) q1 (an i)
  simpa only [Finset.sum_mul] using JetAlgebra.finite_sum uo sf b k le_rfl x hx

theorem tuple {I : Type} [Fintype I] {U : Set X} (uo : IsOpen U) (f : I → X → Y)
    (sf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {n : ℕ} {Q A : ℝ} (q1 : 1 ≤ Q) (an : 0 ≤ A)
    (p : ∀ i, On U (f i) n Q A) : On U (fun x i => f i x) n Q A := by
  intro k hk x hx
  exact FiniteJetTuples.tuple uo f sf k (mul_nonneg an (pow_nonneg (zero_le_one.trans q1) _))
    (fun i => plain (mono (p i) hk (zero_le_one.trans q1) le_rfl) q1 an) k le_rfl x hx

theorem bilinear {U : Set X} (uo : IsOpen U) (L : Y →L[ℝ] Z →L[ℝ] V) {f : X → Y} {g : X → Z}
    (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U) {n : ℕ} {Q A B : ℝ}
    (qn : 0 ≤ Q) (an : 0 ≤ A) (bn : 0 ≤ B) (p : On U f n Q A) (q : On U g n Q B) :
    On U (fun x => L (f x) (g x)) n Q (‖L‖*2^n*A*B) := by
  intro k hk x hx
  have b := L.norm_iteratedFDerivWithin_le_of_bilinear sf sg uo.uniqueDiffOn hx (n := k)
    (WithTop.coe_le_coe.mpr le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ uo hx] at b
  apply b.trans
  have total : (∑ j ∈ Finset.range (k+1), (k.choose j:ℝ)) = 2^k := by exact_mod_cast Nat.sum_range_choose k
  calc
    _ ≤ ‖L‖*∑ j ∈ Finset.range (k+1), (k.choose j:ℝ)*(A*B*Q^k) := by
      apply mul_le_mul_of_nonneg_left _ (L.opNorm_nonneg)
      apply Finset.sum_le_sum
      intro j hj
      have jk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply (mul_le_mul (mul_le_mul_of_nonneg_left (p j (jk.trans hk) x hx) (Nat.cast_nonneg _))
        (q (k-j) ((Nat.sub_le k j).trans hk) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg an (pow_nonneg qn _)))).trans_eq
      calc
        _ = (k.choose j:ℝ)*(A*B*(Q^j*Q^(k-j))) := by ring
        _ = _ := by rw [←pow_add,show j+(k-j)=k by omega]
    _ = ‖L‖*(2^k*(A*B*Q^k)) := by rw [←Finset.sum_mul,total]
    _ ≤ ‖L‖*(2^n*(A*B*Q^k)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg (mul_nonneg an bn) (pow_nonneg qn _))) (L.opNorm_nonneg)
    _ = _ := by ring

theorem add {U : Set X} (uo : IsOpen U) {f g : X → Y} (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U)
    {n : ℕ} {Q A B : ℝ} (p : On U f n Q A) (q : On U g n Q B) : On U (f+g) n Q (A+B) := by
  intro k hk x hx
  rw [iteratedFDeriv_add_apply ((sf.contDiffAt (uo.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))
    ((sg.contDiffAt (uo.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (p k hk x hx) (q k hk x hx))

theorem mul {U : Set X} (uo : IsOpen U) {f g : X → ℝ} (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U)
    {n : ℕ} {Q A B : ℝ} (qn : 0 ≤ Q) (an : 0 ≤ A) (bn : 0 ≤ B) (p : On U f n Q A) (q : On U g n Q B) :
    On U (fun x => f x*g x) n Q (2^n*A*B) := by
  have e := bilinear uo (ContinuousLinearMap.mul ℝ ℝ) sf sg qn an bn p q
  simpa only [ContinuousLinearMap.mul_apply',ContinuousLinearMap.opNorm_mul,one_mul] using e

theorem const_mul {U : Set X} (uo : IsOpen U) {f : X → ℝ} (sf : ContDiffOn ℝ ∞ f U)
    {n : ℕ} {Q A : ℝ} (c : ℝ) (p : On U f n Q A) : On U (fun x => c*f x) n Q (‖c‖*A) := by
  have e := post uo sf (ContinuousLinearMap.mul ℝ ℝ c) p
  simpa only [ContinuousLinearMap.opNorm_mul_apply] using e

theorem direction {U : Set X} (uo : IsOpen U) {f : X → Y} (sf : ContDiffOn ℝ ∞ f U)
    {n : ℕ} {Q A : ℝ} (v : X) (hv : ‖v‖ ≤ 1) (qn : 0 ≤ Q) (an : 0 ≤ A)
    (p : On U f (n+1) Q A) : On U (fun x => fderiv ℝ f x v) n Q (A*Q) := by
  let L := ContinuousLinearMap.apply ℝ Y v
  have sn := sf.fderiv_of_isOpen uo (m := (∞ : WithTop ℕ∞)) (by simp)
  have z := post uo sn L (derivative p)
  have ln : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun D => (D.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_left hv D.opNorm_nonneg).trans_eq (mul_comm _ _))
  exact mono z le_rfl qn (mul_le_of_le_one_left (mul_nonneg an qn) ln)

theorem compact_model {V : Set Y} (vo : IsOpen V) (F : Y → Z) (sf : ContDiffOn ℝ ∞ F V)
    (K : Set Y) (ck : IsCompact K) (sub : K ⊆ V) (n : ℕ) (M : ℝ) (mn : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set X}, IsOpen U → ∀ g : X → Y, ContDiffOn ℝ ∞ g U →
      MapsTo g U K → ∀ Q ≥ 1, On U g n Q M → On U (F ∘ g) n Q C := by
  obtain ⟨A,an,ext⟩ := FiniteModelFamily.compact_jets V vo F sf K ck sub n
  let costs (j : ℕ) := GuardedComposition.constant (fun _ => A) (fun _ => M) j
  have cn (j : ℕ) : 0 ≤ costs j := GuardedComposition.constant_nonneg (fun _ => an) (fun _ => mn) j
  refine ⟨∑ j ∈ Finset.range (n+1), costs j,Finset.sum_nonneg (fun j _ => cn j),?_⟩
  intro U uo g sg maps Q q1 p j hj x hx
  have bd := GuardedComposition.at_fixed_outer (sf.contDiffAt (vo.mem_nhds (sub (maps hx))))
    (sg.contDiffAt (uo.mem_nhds hx)) j 0 q1 (fun _ => an) (fun _ => mn)
    (fun l hl => ext (g x) (maps hx) l (hl.trans hj))
    (fun l hl => by simpa only [Nat.sub_zero] using p l (hl.trans hj) x hx)
  simp only [Nat.sub_zero] at bd
  exact bd.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => cn j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (pow_nonneg (zero_le_one.trans q1) _))

end
end Conformal49.ScaledJets
