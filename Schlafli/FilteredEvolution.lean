import Schlafli.PhysicalGalerkin
import Schlafli.CutoffCommutator

namespace Schlafli.FilteredEvolution
open Set Matrix PhysicalGalerkin
open scoped BigOperators
noncomputable section

/-- A fixed Lipschitz frequency profile. Only the spatial Fourier series
is differentiated; the frequency multiplier need only be Lipschitz. -/
def profile (x : ℝ × ℝ) : ℝ := max 0 (min 1 (2-‖x‖))
theorem profile_range (x : ℝ × ℝ) : profile x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem profile_core (x : ℝ × ℝ) (h : ‖x‖ ≤ 1) : profile x = 1 := by
  simp [profile,min_eq_left (show 1 ≤ 2-‖x‖ by linarith)]
theorem profile_outer (x : ℝ × ℝ) (h : 2 ≤ ‖x‖) : profile x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))
theorem profile_lip (x y : ℝ × ℝ) : |profile x-profile y| ≤ ‖x-y‖ := by
  have z := abs_le.mp (abs_norm_sub_norm_le x y)
  rw [abs_le]
  unfold profile
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith [z.1,z.2,norm_nonneg (x-y)]

def damp {W : Finset Mode} (σ : Mode → ℝ) (u : State W) : State W :=
  fun i => (σ i.2.val : ℂ)*u i

def filter (W : Finset Mode) (σ : Mode → ℝ) (f : Field) : Field :=
  ∑ k : W, (((σ k.val : ℂ)*coeff k.val f) • UnitAddTorus.mFourier k.val)

def weightedCell {W : Finset Mode} (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block)
    (i k : Pair W) : ℂ →L[ℝ] ℂ := (σ i.2.val*σ k.2.val) • kernel A B i k

theorem weighted_row {W : Finset Mode} (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block)
    (u : State W) (i : Pair W) (f : Comps → Field) :
    (∑ k : Pair W, weightedCell σ A B i k (u k)) + (σ i.2.val : ℂ)* coeff i.2.val (f i.1)
      = (σ i.2.val : ℂ)*coeff i.2.val (rhs A B (damp σ u) i.1 + f i.1) := by
  rw [map_add,coeff_rhs,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp [weightedCell,kernel,damp,Complex.real_smul,mul_comm,mul_assoc,mul_left_comm]

/-- For the actual variable-coefficient operator on the physical torus, both
sides of its first-order generator carry the same Fourier cutoff. -/
theorem finite {a b : ℝ} (hab : a < b) (W : Finset Mode) (σ : Mode → ℝ)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc a b))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b)) (x₀ : State W) :
    ∃ u : ℝ → State W, u a = x₀ ∧ ContDiffOn ℝ Order u (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ i z, HasDerivWithinAt (fun r => synth (u r) i z)
        (filter W σ (rhs (A t) (B t) (damp σ (u t)) i + f t i) z) (Icc a b) t := by
  have hc (i k : Pair W) : ContDiffOn ℝ Order
      (fun t => column (A t) (B t) i.1 k.1 k.2.val) (Icc a b) :=
    ((hb _ _).mul contDiffOn_const).add
      (((ha 0 _ _).mul contDiffOn_const).add ((ha 1 _ _).mul contDiffOn_const))
  have hk (i k : Pair W) : ContDiffOn ℝ Order
      (fun t => weightedCell σ (A t) (B t) i k) (Icc a b) := by
    unfold weightedCell kernel
    apply ContDiffOn.const_smul
    exact (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
      (((coeff i.2.val).restrictScalars ℝ).contDiff.comp_contDiffOn (hc i k))
  let forcing (t : ℝ) (i : Pair W) := (σ i.2.val : ℂ)*coeff i.2.val (f t i.1)
  have ff : ContDiffOn ℝ Order forcing (Icc a b) :=
    contDiffOn_pi.mpr fun i => contDiffOn_const.mul (((coeff i.2.val).restrictScalars ℝ).contDiff.comp_contDiffOn (hf i.1))
  obtain ⟨u,hu,sm,du⟩ := TimeGalerkin.smooth_coupled_modes hab
    (fun t => weightedCell (W:=W) σ (A t) (B t)) forcing hk ff x₀
  refine ⟨u,hu,sm,fun t ht i z => ?_⟩
  have step (k : W) : HasDerivWithinAt (fun r => u r (i,k))
      ((σ k.val : ℂ)*coeff k.val (rhs (A t) (B t) (damp σ (u t)) i + f t i)) (Icc a b) t := by
    have d := ((ContinuousLinearMap.proj (R:=ℝ) (i,k) : State W →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t (du t ht)
    exact (weighted_row σ (A t) (B t) (u t) (i,k) (f t)) ▸ d
  simpa [filter,synth,ContinuousMap.sum_apply] using HasDerivWithinAt.sum
    (u:=Finset.univ) (fun (k : W) _ => (step k).mul_const (UnitAddTorus.mFourier k.val z))

#print axioms profile_lip
#print axioms finite
end
end Schlafli.FilteredEvolution
