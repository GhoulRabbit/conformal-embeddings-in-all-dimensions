import Conformal49.FiniteDepthGate

/-! An exact inverse on the physical equations using the same fixed transport
depth at every Fourier frequency. The common ball is chosen from the low
packet bound before the atlas or the source. -/
namespace Conformal49.FiniteDepthInverse
open Set Filter Matrix TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open VectorParametrix TorusGate FrequencySeries
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section
variable {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)

def solution (v : E) (f : TorusFourier.Field) (i : Fin 4) : E → ℝ :=
  FiniteDepthFourier.series (tail f) (fun k => a.profileAt v 8 (angles k) (radius k) i)

include op hg piv in
theorem identity (v : E) (f : TorusFourier.Field) (hf : ContDiff ℝ ord (f ∘ descend)) :
    (∀ i, ContDiffOn ℝ ord (solution a v f i) (Metric.ball x₀ a.inner)) ∧
    ∀ x ∈ Metric.ball x₀ a.inner, ∀ i, reducedOperator G (solution a v f) x i =
      (f (descend x)).re*v i + FiniteAtlasResponse.error a v f i x := by
  have jets (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k i x, x ∈ Metric.ball x₀ a.inner →
      ‖iteratedFDeriv ℝ s (a.profileAt v 8 (angles k) (radius k) i) x‖ ≤ C*(radius k)^(s+1) := by
    obtain ⟨C,cn,cap⟩ := a.both_bounds op hg piv v 8 s
    exact ⟨C,cn,fun k i x hx => ((cap _ _ (radius_ge k) i x hx).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (radius_ge k) (Nat.le_succ s)) cn)⟩
  obtain ⟨sm,eqn⟩ := rapid_fields angles radius (tail f) (fun k => a.profileAt v 8 (angles k) (radius k))
    (fun k => a.defectAt v 8 (angles k) (radius k))
    (fun k i => (a.smooth_pair op hg piv v 8 (angles k) (radius_ge k) i).1)
    (fun k c x hx i => a.packet_identity op hg piv v 8 (angles k) (radius_ge k) c hx i) jets (rapid_tail f hf)
  refine ⟨sm,?_⟩
  intro x hx i
  have e := eqn x hx i
  rw [source_identity f hf v i x] at e
  change reducedOperator G (solution a v f) x i = _ at e
  rw [e]
  dsimp only [FiniteAtlasResponse.error,FiniteDepthFourier.series]
  ring

def combined (F : Inputs) (i : Fin 4) (x : E) := ∑ j, solution a (unitVector j) (F j) i x

include op hg piv in
theorem combined_identity (F : Inputs) (sF : ∀ j, ContDiff ℝ ord (F j ∘ descend)) :
    (∀ i, ContDiffOn ℝ ord (combined a F i) (Metric.ball x₀ a.inner)) ∧
    ∀ x ∈ Metric.ball x₀ a.inner, ∀ i, reducedOperator G (combined a F) x i =
      (F i (descend x)).re + FiniteAtlasResponse.combined a F i x := by
  have h (j : Fin 4) := identity a op hg piv (unitVector j) (F j) (sF j)
  refine ⟨fun i => ContDiffOn.sum (fun j _ => (h j).1 i),?_⟩
  intro x hx i
  have hs (j k : Fin 4) := (((h j).1 k).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp [ord])
  have eqn := congrFun (OperatorEntries.op_sum G (fun j => solution a (unitVector j) (F j)) hs Finset.univ) i
  change reducedOperator G (combined a F) x i = _ at eqn
  simp only [Finset.sum_apply] at eqn
  rw [eqn]
  simp only [fun j => (h j).2 x hx i,Finset.sum_add_distrib,FiniteAtlasResponse.combined]
  simp [unitVector]

theorem for_atlases (x₀ : E) {b ρ A : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (an : 0 ≤ A) :
    ∃ t > 0, t ≤ min b ρ ∧ ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere),
      a.inner = b → IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      (∀ j (k : Mode) i x, x ∈ Metric.ball x₀ a.inner →
        ‖a.defectAt (unitVector j) 8 (angles k) (radius k) i x‖ ≤ A/radius k^8) →
      ∀ (f : Fin 4 → E → ℝ), (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ F : Inputs, (∀ i, ContDiff ℝ ord (F i ∘ descend)) ∧
        (∀ i, ContDiffOn ℝ ord (combined a F i) (Metric.ball x₀ a.inner)) ∧
        ∀ x ∈ Metric.ball x₀ t, ∀ i, reducedOperator G (combined a F) x i = f i x := by
  obtain ⟨χ,sc,near,gate⟩ := FiniteDepthGate.common x₀ b A an
  obtain ⟨d⟩ := BallChart.exists_chart x₀ hb
  obtain ⟨q⟩ := BallChart.exists_chart x₀ hρ
  have one : ∀ᶠ x in 𝓝 x₀, χ (descend x) = 1 :=
    (PeriodicJets.quotient.continuous.continuousAt (x := x₀)).tendsto near
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp ((one.and d.identity_near).and q.identity_near)
  let t := min s (min b ρ)
  refine ⟨t,lt_min hs (lt_min hb hρ),min_le_right ..,?_⟩
  intro Ω G a inner op hg piv bound f sf
  subst b
  let data : Data := fun i => ⟨f i ∘ q.pos,(sf i).continuousOn.comp_continuous q.continuous q.inside⟩
  have sd (i : Fin 4) : ContDiff ℝ ord (data i ∘ descend) :=
    (sf i).comp_contDiff q.smooth (fun x => q.inside (descend x))
  obtain ⟨h,_,sh,inv⟩ := FiniteDepthCorrector.correct a op hg piv d χ sc
    (gate a rfl op hg piv d bound) data sd
  have input (j : Fin 4) : ContDiff ℝ ord (cut χ h j ∘ descend) := weighted_smooth χ _ sc (sh j)
  obtain ⟨su,sol⟩ := combined_identity a op hg piv (cut χ h) input
  refine ⟨cut χ h,input,su,?_⟩
  intro x hx i
  have atx := sub (Metric.ball_subset_ball (min_le_left s (min a.inner ρ)) hx)
  have dx : d.pos (descend x) = x := atx.1.2
  have qx : q.pos (descend x) = x := atx.2
  have cx : χ (descend x) = 1 := atx.1.1
  have inb := Metric.ball_subset_ball ((min_le_right s (min a.inner ρ)).trans (min_le_left ..)) hx
  rw [sol x inb i]
  have eqn := congrArg (fun y : Data => y i (descend x)) inv
  change h i (descend x) + FiniteAtlasResponse.combined a (cut χ h) i (d.pos (descend x)) =
    f i (q.pos (descend x)) at eqn
  rw [dx,qx] at eqn
  change χ (descend x)*h i (descend x) + FiniteAtlasResponse.combined a (cut χ h) i x = _
  rwa [cx,one_mul]

end
end Conformal49.FiniteDepthInverse
