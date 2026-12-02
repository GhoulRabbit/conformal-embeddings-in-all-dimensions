import Conformal49.PhysicalJetBounds
import Conformal49.TorusGate
import Mathlib.Data.Nat.Choose.Sum

namespace Conformal49.JetAlgebra
open Set Filter TorusFourier PhysicalJetBounds TorusGate
open scoped Topology ContDiff
noncomputable section

variable {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem sub {U : Set D} (uo : IsOpen U) {f g : D → V} {n : ℕ} {A B : ℝ}
    (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U) (hf : JetsOn U f n A) (hg : JetsOn U g n B) :
    JetsOn U (f-g) n (A+B) := by
  intro m hm x hx
  rw [sub_eq_add_neg,iteratedFDeriv_add_apply (f := f) (g := -g) (i := m)
    ((sf.contDiffAt (uo.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))
    (((sg.contDiffAt (uo.mem_nhds hx)).neg).of_le (WithTop.coe_le_coe.mpr le_top)),
    iteratedFDeriv_neg_apply]
  exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add (hf m hm x hx) (hg m hm x hx))

theorem finite_sum {I : Type} [Fintype I] {U : Set D} (uo : IsOpen U) {f : I → D → V} {n : ℕ} {A : I → ℝ}
    (sf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hf : ∀ i, JetsOn U (f i) n (A i)) :
    JetsOn U (fun x => ∑ i, f i x) n (∑ i, A i) := by
  intro m hm x hx
  rw [← iteratedFDerivWithin_of_isOpen m uo hx,iteratedFDerivWithin_sum_apply uo.uniqueDiffOn hx
    (fun i _ => ((sf i x hx).of_le (WithTop.coe_le_coe.mpr le_top)))]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [iteratedFDerivWithin_of_isOpen m uo hx]
  exact hf i m hm x hx

theorem sup_of_periodic {f : Torus → V} (hc : Continuous f) {n : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hf : JetsOn univ (f ∘ descend) n A) : ‖(⟨f,hc⟩ : C(Torus,V))‖ ≤ A := by
  refine (ContinuousMap.norm_le _ ha).mpr fun z => ?_
  obtain ⟨x,rfl⟩ := PeriodicJets.quotient.surjective z
  simpa only [norm_iteratedFDeriv_zero,Function.comp_apply,ContinuousMap.coe_mk] using hf 0 (Nat.zero_le _) x (mem_univ _)

theorem multiplier (χ : RF) (sc : ContDiff ℝ ∞ (χ ∘ descend)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : RF) (B : ℝ), 0 ≤ B → ContDiff ℝ ∞ (f ∘ descend) →
      JetsOn univ (f ∘ descend) n B → JetsOn univ (weighted χ f ∘ descend) n (C*B) := by
  obtain ⟨A,ha,c⟩ := periodic χ sc n
  let C := ‖Complex.ofRealCLM‖ * (2^n*A)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro f B hB sf b m hm x hx
  let g (y : X) := χ (descend y) * f (descend y)
  have sg : ContDiff ℝ ∞ g := sc.mul sf
  change ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ g) x‖ ≤ C*B
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left sg.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  apply (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
  have st := norm_iteratedFDeriv_mul_le sc sf x (n := m) (WithTop.coe_le_coe.mpr le_top)
  have sm : (∑ j ∈ Finset.range (m+1), (m.choose j:ℝ)) = 2^m := by exact_mod_cast Nat.sum_range_choose m
  have h : ‖iteratedFDeriv ℝ m g x‖ ≤ (2^m*A)*B := by
    apply st.trans
    rw [← sm,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have jm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (c j (jm.trans hm) x hx) (by positivity))
      (b (m-j) (by omega) x hx) (norm_nonneg _) (by positivity)
  have two : (2:ℝ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) hm
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two (by linarith)) hB))
    (norm_nonneg _)).trans_eq
  dsimp only [C]; ring

theorem weighted_norm (χ f : RF) : ‖weighted χ f‖ ≤ ‖χ‖*‖f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  change ‖(↑(χ z*f z):ℂ)‖ ≤ _
  rw [Complex.norm_real,norm_mul]
  exact mul_le_mul (χ.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

end
end Conformal49.JetAlgebra
