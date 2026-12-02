import Conformal49.VectorParametrix
import Mathlib.Topology.MetricSpace.Contracting

/-! Exact solutions of the linearized four-component system at a fixed
regular background. The output ball is chosen before the forcing function. -/
namespace Conformal49.ExactReducedSolve
open Set Filter Matrix TorusFourier PeriodicParametrix RegularizedModes TorusGate VectorParametrix
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff NNReal
noncomputable section

theorem correct {G : E → W} {x₀ : E} {b : ℝ} (a : Blocks G x₀ b)
    (d : BallChart.Chart x₀ b) (χ : RF)
    (small : ∀ h k : Data, ‖response a d χ h - response a d χ k‖ ≤ (1/2:ℝ)*‖h-k‖)
    (f : Data) (sf : ∀ i, ContDiff ℝ ord (f i ∘ descend)) :
    ∃ h : Data, (∀ i, ContDiff ℝ ord (h i ∘ descend)) ∧
      ∀ z i, h i z + response a d χ h i z = f i z := by
  let T (h : Data) := f - response a d χ h
  have contr : ContractingWith (1/2:ℝ≥0) T := by
    refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul (fun h k => ?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    have diff : T h-T k = -(response a d χ h-response a d χ k) := by unfold T; abel
    rw [diff,norm_neg]
    simpa using small h k
  let h := ContractingWith.fixedPoint T contr
  have fix : T h = h := contr.fixedPoint_isFixedPt
  have val (z : Torus) (i : Fin 4) : f i z - response a d χ h i z = h i z :=
    congrArg (fun u : Data => u i z) fix
  refine ⟨h,?_,fun z i => by linarith [val z i]⟩
  intro i
  have eq : (h i ∘ descend) = (fun x : E => f i (descend x)-response a d χ h i (descend x)) :=
    funext fun x => (val _ _).symm
  rw [eq]
  exact (sf i).sub (response_smooth a d χ h i)

theorem on_balls {G : E → W} {x₀ : E} {b ρ : ℝ} (a : Blocks G x₀ b) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ s > 0, s ≤ min b ρ ∧ ∀ f : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (Metric.ball x₀ b)) ∧
        ∀ x ∈ Metric.ball x₀ s, ∀ i, reducedOperator G u x i = f i x := by
  obtain ⟨d⟩ := BallChart.exists_chart x₀ hb
  obtain ⟨q⟩ := BallChart.exists_chart x₀ hρ
  obtain ⟨χ,sχ,nχ,contract⟩ := small_response a d
  have gate : ∀ᶠ x in 𝓝 x₀, χ (descend x) = 1 :=
    (PeriodicJets.quotient.continuous.continuousAt (x := x₀)).tendsto nχ
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp ((gate.and d.identity_near).and q.identity_near)
  let t := min s (min b ρ)
  refine ⟨t,lt_min hs (lt_min hb hρ),min_le_right _ _,?_⟩
  intro f sf
  let data : Data := fun i => ⟨f i ∘ q.pos,(sf i).continuousOn.comp_continuous q.continuous q.inside⟩
  have sd (i : Fin 4) : ContDiff ℝ ord (data i ∘ descend) := (sf i).comp_contDiff q.smooth (fun x => q.inside (descend x))
  obtain ⟨h,sh,inv⟩ := correct a d χ contract data sd
  have input (i : Fin 4) : ContDiff ℝ ord (cut χ h i ∘ descend) := weighted_smooth χ _ sχ (sh i)
  obtain ⟨su,solves⟩ := VectorParametrix.identity a (cut χ h) input
  refine ⟨sol a (cut χ h),su,?_⟩
  intro x hx i
  have xx := sub (Metric.ball_subset_ball (min_le_left s (min b ρ)) hx)
  have cx : χ (descend x) = 1 := xx.1.1
  have dx : d.pos (descend x) = x := xx.1.2
  have qx : q.pos (descend x) = x := xx.2
  have inb := Metric.ball_subset_ball ((min_le_right s (min b ρ)).trans (min_le_left b ρ)) hx
  rw [solves x inb i]
  have eq := inv (descend x) i
  change h i (descend x) + remField a (cut χ h) i (d.pos (descend x)) = f i (q.pos (descend x)) at eq
  rw [dx,qx] at eq
  change χ (descend x)*h i (descend x) + remField a (cut χ h) i x = f i x
  rwa [cx,one_mul]

theorem regular_background {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω)
    (reg : ∀ η ∈ Sphere, gradient (principalCoefficient G x₀,η) ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s > 0, s ≤ ρ ∧ ∀ f : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (Metric.ball x₀ s)) ∧
        ∀ x ∈ Metric.ball x₀ s, ∀ i, reducedOperator G u x i = f i x := by
  obtain ⟨b,hb,blocks⟩ := on_regular_set op hg piv hx (isCompact_sphere (0:E) 1) reg
  let a : Blocks G x₀ b := fun j => (blocks (unitVector j)).some
  obtain ⟨s,hs,sub,solve⟩ := on_balls a hb hρ
  refine ⟨s,hs,sub.trans (min_le_right _ _),?_⟩
  intro f sf
  obtain ⟨u,su,eq⟩ := solve f sf
  exact ⟨u,fun i => (su i).mono (Metric.ball_subset_ball (sub.trans (min_le_left _ _))),eq⟩

end
end Conformal49.ExactReducedSolve
