import Conformal49.PeriodicJets
import Conformal49.BallChart
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Physical finite-order bounds on a fixed open set. Pullback by a
fixed periodic chart costs no derivatives of the function being pulled back. -/
namespace Conformal49.PhysicalJetBounds
open Set Filter TorusFourier
open scoped Topology ContDiff
noncomputable section
variable {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]

def JetsOn (U : Set D) (f : D → V) (n : ℕ) (M : ℝ) : Prop :=
  ∀ m ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ m f x‖ ≤ M

theorem of_orders {U : Set D} {f : D → V} {n : ℕ} {A : ℕ → ℝ}
    (nn : ∀ m, 0 ≤ A m) (est : ∀ m ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ m f x‖ ≤ A m) :
    JetsOn U f n (∑ m ∈ Finset.range (n+1), A m) := by
  intro m hm x hx
  exact (est m hm x hx).trans (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

theorem lower_order {U : Set D} {f : D → V} {m n : ℕ} {M : ℝ} (h : JetsOn U f n M) (mn : m ≤ n) :
    JetsOn U f m M := fun j hj => h j (hj.trans mn)

private theorem translate_jets (p : Torus → V) (m : ℕ) {x y : X} (h : descend x = descend y) :
    iteratedFDeriv ℝ m (p ∘ descend) x = iteratedFDeriv ℝ m (p ∘ descend) y := by
  have same : (fun z : X => (p ∘ descend) (x+z)) = (fun z => (p ∘ descend) (y+z)) := by
    funext z; simp only [Function.comp_apply,PeriodicJets.descend_add,h]
  have eq := congrArg (fun g : X → V => iteratedFDeriv ℝ m g 0) same
  simpa only [iteratedFDeriv_comp_add_left,add_zero] using eq

theorem periodic (p : Torus → V) (hf : ContDiff ℝ ∞ (p ∘ descend)) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ JetsOn univ (p ∘ descend) n A := by
  let lift := Function.surjInv PeriodicJets.quotient.surjective
  have eq (m : ℕ) (x : X) : iteratedFDeriv ℝ m (p ∘ descend) (lift (descend x)) =
      iteratedFDeriv ℝ m (p ∘ descend) x := translate_jets p m (Function.rightInverse_surjInv PeriodicJets.quotient.surjective _)
  have each (m : ℕ) : ∃ C : ℝ, ∀ x : X, ‖iteratedFDeriv ℝ m (p ∘ descend) x‖ ≤ C := by
    let J := (iteratedFDeriv ℝ m (p ∘ descend)) ∘ lift
    have jc : Continuous J := by
      apply PeriodicJets.quotient.continuous_comp_iff.mp
      change Continuous (fun x => iteratedFDeriv ℝ m (p ∘ descend) (lift (descend x)))
      simp_rw [eq]
      exact hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨C,cap⟩ := isCompact_univ.exists_bound_of_continuousOn jc.continuousOn
    exact ⟨C,fun x => by simpa only [J,Function.comp_apply,eq] using cap (descend x) (mem_univ _)⟩
  choose C b using each
  let A := ∑ j ∈ Finset.range (n+1), max 0 (C j)
  have nn : 0 ≤ A := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  refine ⟨1+A,by linarith,?_⟩
  have all : JetsOn univ (p ∘ descend) n A := of_orders (fun j => le_max_left 0 (C j))
    (fun j _ x _ => (b j x).trans (le_max_right _ _))
  exact fun m hm x hx => (all m hm x hx).trans (by linarith)

theorem pullback {U : Set D} (uo : IsOpen U) (p : Torus → D) (sp : ContDiff ℝ ∞ (p ∘ descend))
    (inside : ∀ z, p z ∈ U) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : D → V) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ ∞ f U → JetsOn U f n M → JetsOn univ (f ∘ p ∘ descend) n (C*M) := by
  obtain ⟨A,ha,bound⟩ := periodic p sp n
  refine ⟨n.factorial*A^n,by positivity,?_⟩
  intro f M hM sf jets m hm x hx
  have inU (x : X) : (p ∘ descend) x ∈ U := inside _
  have est := norm_iteratedFDerivWithin_comp_le sf sp.contDiffOn (n := m) (WithTop.coe_le_coe.mpr le_top)
    uo.uniqueDiffOn uniqueDiffOn_univ (fun y _ => inU y) (mem_univ x) (C := M) (D := A)
    (fun j hj => by rw [iteratedFDerivWithin_of_isOpen _ uo (inU x)]; exact jets j (hj.trans hm) _ (inU x))
    (fun j hj hjm => by rw [iteratedFDerivWithin_univ]; exact (bound j (hjm.trans hm) x hx).trans (le_self_pow₀ ha (by omega)))
  rw [iteratedFDerivWithin_univ] at est
  apply est.trans
  have fac : (m.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hm
  calc
    (m.factorial:ℝ)*M*A^m = ((m.factorial:ℝ)*A^m)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul fac (pow_le_pow_right₀ ha hm) (by positivity) (by positivity)) hM

end
end Conformal49.PhysicalJetBounds
