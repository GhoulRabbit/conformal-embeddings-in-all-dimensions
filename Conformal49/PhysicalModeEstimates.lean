import Conformal49.FrequencyJetBounds
import Conformal49.JetAlgebra
import Conformal49.VectorParametrix

/-! A source bound through order s+9 controls the constructed solution
through order s. The remainder is bounded in every order by a zeroth-order
source norm. All constants in this file pertain to the chosen background. -/
namespace Conformal49.PhysicalModeEstimates
open Set Filter Matrix TorusFourier FrequencyGrid PeriodicParametrix RegularizedModes
open PhysicalJetBounds TorusGate VectorParametrix
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff
noncomputable section

theorem coefficients (f : TorusFourier.Field) (hf : ContDiff ℝ ord (f ∘ descend)) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (b : JetsOn univ (f ∘ descend) n B) (k : Mode) : ‖coeff f k‖*(radius k)^n ≤ 5*B := by
  obtain ⟨v,base,dv,cap⟩ := PeriodicJets.controlled_tower f hf
  apply (RapidFourier.bound_by_tower f v base dv n k).trans
  have center : ‖f‖ ≤ B := JetAlgebra.sup_of_periodic f.continuous hB b
  have bound (i : Fin 4) : ‖v i n‖ ≤ B := cap i n B hB (fun x => b n le_rfl x (mem_univ x))
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at sum
  norm_num at sum
  linarith

variable {G : E → W} {x₀ : E} {b : ℝ}
theorem single_solution {v : E} (a : Modes G x₀ b Sphere v) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : TorusFourier.Field) (B : ℝ), 0 ≤ B → ContDiff ℝ ord (f ∘ descend) →
      JetsOn univ (f ∘ descend) (s+9) B → ∀ i, JetsOn (Metric.ball x₀ b) (solution a f i) s (C*B) := by
  choose A nn est using FrequencyJetBounds.solution_bound a
  let C := (∑ j ∈ Finset.range (s+1), A j)*5
  have cc : 0 ≤ C := mul_nonneg (Finset.sum_nonneg (fun j _ => nn j)) (by norm_num)
  refine ⟨C,cc,?_⟩
  intro f B hB hf jets i
  have ords (j : ℕ) (hj : j ≤ s) (x : E) (hx : x ∈ Metric.ball x₀ b) :=
    est j f (5*B) hf (coefficients f hf hB (lower_order jets (Nat.add_le_add_right hj 9))) i x hx
  have all := of_orders (fun j => mul_nonneg (nn j) (by positivity : 0 ≤ 5*B)) ords
  simpa only [C,← Finset.sum_mul,mul_assoc] using all

theorem single_error {v : E} (a : Modes G x₀ b Sphere v) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : TorusFourier.Field) (D : ℝ), (∀ k, ‖coeff f k‖ ≤ D) →
      ∀ i, JetsOn (Metric.ball x₀ b) (error a f i) s (C*D) := by
  choose A nn est using FrequencyJetBounds.error_bound a
  refine ⟨∑ j ∈ Finset.range (s+1), A j,Finset.sum_nonneg (fun j _ => nn j),?_⟩
  intro f D cap i
  have dp := (norm_nonneg _).trans (cap 0)
  have bd := of_orders (n := s) (fun j => mul_nonneg (nn j) dp)
    (fun j _ x hx => est j f D cap i x hx)
  simpa only [Finset.sum_mul] using bd

theorem solution (a : Blocks G x₀ b) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Inputs) (B : ℝ), 0 ≤ B → (∀ j, ContDiff ℝ ord (F j ∘ descend)) →
      (∀ j, JetsOn univ (F j ∘ descend) (s+9) B) →
        ∀ i, JetsOn (Metric.ball x₀ b) (sol a F i) s (C*B) := by
  choose A nn est using fun j => single_solution (a j) s
  refine ⟨∑ j, A j,Finset.sum_nonneg (fun j _ => nn j),?_⟩
  intro F B hB sf bnd i
  have bd := JetAlgebra.finite_sum Metric.isOpen_ball
    (fun j => (smooth_identity (a j) (F j) (sf j)).1 i)
    (fun j => est j (F j) B hB (sf j) (bnd j) i)
  simpa only [sol,Finset.sum_mul] using bd

theorem response (a : Blocks G x₀ b) (d : BallChart.Chart x₀ b) (χ : RF) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Data) i, JetsOn univ (VectorParametrix.response a d χ h i ∘ descend) s (C*‖h‖) := by
  choose A nn est using fun j => single_error (a j) s
  obtain ⟨P,pn,pull⟩ := pullback (V := ℝ) Metric.isOpen_ball d.pos d.smooth d.inside s
  let S := ∑ j, A j
  have sn : 0 ≤ S := Finset.sum_nonneg (fun j _ => nn j)
  refine ⟨P*S*‖χ‖,by positivity,?_⟩
  intro h i
  have cap (j : Fin 4) (k : Mode) : ‖coeff (cut χ h j) k‖ ≤ ‖χ‖*‖h‖ :=
    (coeff_sup _ k).trans ((JetAlgebra.weighted_norm χ (h j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _)))
  have combined := JetAlgebra.finite_sum Metric.isOpen_ball
    (fun j => error_smooth (a j) (cut χ h j) i)
    (fun j => est j (cut χ h j) _ (cap j) i)
  have all : JetsOn (Metric.ball x₀ b) (remField a (cut χ h) i) s (S*(‖χ‖*‖h‖)) := by
    simpa only [remField,S,Finset.sum_mul] using combined
  have final := pull (remField a (cut χ h) i) _ (by positivity) (rem_smooth a _ i) all
  simpa only [mul_assoc] using final

end
end Conformal49.PhysicalModeEstimates
