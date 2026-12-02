import Conformal49.ParametrixContinuity
import Conformal49.TorusGate
import Conformal49.BallChart

/-! Assembly of the scalar sources and uniform smallness of the full
four-component remainder on the periodically extended physical chart. -/
namespace Conformal49.VectorParametrix
open Set Filter Matrix TorusFourier PeriodicParametrix ParametrixContinuity RegularizedModes TorusGate
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff
noncomputable section

abbrev Inputs := Fin 4 → TorusFourier.Field
abbrev Data := Fin 4 → RF
abbrev Blocks (G : E → W) (x₀ : E) (b : ℝ) := (j : Fin 4) → Modes G x₀ b Sphere (unitVector j)
variable {G : E → W} {x₀ : E} {b : ℝ} (a : Blocks G x₀ b)

def sol (F : Inputs) (i : Fin 4) (x : E) := ∑ j, solution (a j) (F j) i x
def remField (F : Inputs) (i : Fin 4) (x : E) := ∑ j, error (a j) (F j) i x

theorem identity (F : Inputs) (sf : ∀ j, ContDiff ℝ ord (F j ∘ descend)) :
    (∀ i, ContDiffOn ℝ ord (sol a F i) (Metric.ball x₀ b)) ∧
    ∀ x ∈ Metric.ball x₀ b, ∀ i, reducedOperator G (sol a F) x i = (F i (descend x)).re + remField a F i x := by
  have h (j : Fin 4) := smooth_identity (a j) (F j) (sf j)
  refine ⟨fun i => ContDiffOn.sum (fun j _ => (h j).1 i),?_⟩
  intro x hx i
  have hs (j k : Fin 4) := (((h j).1 k).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp [ord])
  have eq := congrFun (OperatorEntries.op_sum G (fun j => solution (a j) (F j)) hs Finset.univ) i
  change reducedOperator G (sol a F) x i = _ at eq
  simp only [Finset.sum_apply] at eq
  rw [eq]
  simp only [fun j => (h j).2 x hx i,Finset.sum_add_distrib,remField]
  simp [unitVector]

theorem rem_smooth (F : Inputs) (i : Fin 4) : ContDiffOn ℝ ord (remField a F i) (Metric.ball x₀ b) :=
  ContDiffOn.sum fun j _ => error_smooth (a j) (F j) i

def cut (χ : RF) (h : Data) : Inputs := fun j => weighted χ (h j)

variable (d : BallChart.Chart x₀ b)
def response (χ : RF) (h : Data) : Data := fun i =>
  ⟨remField a (cut χ h) i ∘ d.pos,(rem_smooth a _ i).continuousOn.comp_continuous d.continuous d.inside⟩

theorem response_smooth (χ : RF) (h : Data) (i : Fin 4) :
    ContDiff ℝ ord (response a d χ h i ∘ descend) := by
  apply contDiffOn_univ.mp
  exact (rem_smooth a _ i).comp d.smooth.contDiffOn (fun x _ => d.inside (descend x))

theorem common_gate (x₀ : E) (b : ℝ) (C : Fin 4 → ℝ) (pos : ∀ j, 0 ≤ C j) :
    ∃ χ : RF, ContDiff ℝ ord (χ ∘ descend) ∧
      (χ : Torus → ℝ) =ᶠ[𝓝 (descend x₀)] (fun _ => 1) ∧
      ∀ {G : E → W} (a : Blocks G x₀ b) (d : BallChart.Chart x₀ b),
        (∀ j (f : TorusFourier.Field) (D : ℝ), (∀ k, ‖coeff f k‖ ≤ D) →
          ∀ i x, x ∈ Metric.ball x₀ b → ‖error (a j) f i x‖ ≤ C j * D) →
        ∀ h k : Data, ‖response a d χ h - response a d χ k‖ ≤ (1/2:ℝ) * ‖h-k‖ := by
  let S := ∑ j, C j
  have spos : 0 ≤ S := Finset.sum_nonneg fun j _ => pos j
  let δ := 1/(2*(1+S))
  have dp : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨χ,sχ,near,cap⟩ := TorusGate.small (descend x₀) dp
  refine ⟨χ,sχ,near,?_⟩
  intro G a d bd h k
  have nn : 0 ≤ (1/2:ℝ)*‖h-k‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg nn).mpr; intro i
  apply (ContinuousMap.norm_le _ nn).mpr; intro z
  have hz := d.inside z
  have D (j : Fin 4) (n : Mode) : ‖coeff (weighted χ (h j - k j)) n‖ ≤ δ*‖h-k‖ :=
    (cap _ n).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (h-k) j) dp.le)
  have est (j : Fin 4) : ‖error (a j) (cut χ h j) i (d.pos z) - error (a j) (cut χ k j) i (d.pos z)‖ ≤ C j * (δ * ‖h-k‖) := by
    rw [← error_sub (a j) _ _ i hz]
    change ‖error (a j) (weighted χ (h j)-weighted χ (k j)) i (d.pos z)‖ ≤ _
    rw [← weighted_sub]
    exact bd j _ _ (D j) _ _ hz
  change ‖(∑ j, error (a j) (cut χ h j) i (d.pos z)) - ∑ j, error (a j) (cut χ k j) i (d.pos z)‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => est j).trans ?_)
  rw [← Finset.sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change S * (1/(2*(1+S))) ≤ 1/2
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem small_response : ∃ χ : RF, ContDiff ℝ ord (χ ∘ descend) ∧
    (χ : Torus → ℝ) =ᶠ[𝓝 (descend x₀)] (fun _ => 1) ∧ ∀ h k : Data,
      ‖response a d χ h - response a d χ k‖ ≤ (1/2:ℝ) * ‖h-k‖ := by
  choose C pos bd using fun j => error_bound (a j)
  obtain ⟨χ,sc,near,works⟩ := common_gate x₀ b C pos
  exact ⟨χ,sc,near,works a d bd⟩

end
end Conformal49.VectorParametrix
