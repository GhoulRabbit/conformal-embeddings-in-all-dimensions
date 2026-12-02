import Conformal49.ExactReducedSolve
import Conformal49.ReferenceNeighborhood

/-! Local surjectivity of the genuine conformal metric differential. At
each admissible background the core is fixed for all symmetric tensors
and all nonvanishing smooth conformal factors. -/
namespace Conformal49.LinearizedGeometry
open Set Filter Matrix PeriodicParametrix ExactReducedSolve
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceFourOriginal (Reference)
open ReferenceOperator ReferenceNeighborhood
open scoped Topology ContDiff InnerProductSpace
noncomputable section

theorem forcing_smooth {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {a : E → ℝ} (ha : ContDiffOn ℝ ord a Ω)
    (ap : ∀ x ∈ Ω, a x ≠ 0) {H : Tensor} (hH : ∀ i j, ContDiffOn ℝ ord (fun x => H x i j) Ω) (i : Fin 4) :
    ContDiffOn ℝ ord (fun x => reducedForcing G a H x i) Ω := by
  let S (j k : Fin 4) (x : E) := H x j k/(2*a x)
  have ss (j k : Fin 4) : ContDiffOn ℝ ord (S j k) Ω :=
    (hH j k).div (contDiffOn_const.mul ha) (fun x hx => mul_ne_zero (by norm_num) (ap x hx))
  let z (x : E) := Fin.append (0:E) (fun k => S (sliceI k) (sliceJ k) x)
  have sz (k : Fin 10) : ContDiffOn ℝ ord (fun x => z x k) Ω := by
    refine Fin.addCases (m := 4) (n := 6) (fun j => ?_) (fun j => ?_) k
    · simpa only [z,Fin.append_left,Pi.zero_apply] using (contDiffOn_const : ContDiffOn ℝ ord (fun _ : E => (0:ℝ)) Ω)
    · simpa only [z,Fin.append_right] using ss (sliceI j) (sliceJ j)
  change ContDiffOn ℝ ord (fun x => (∑ k, (remaining G x * (pivot G x)⁻¹) i k * z x k)-S i 3 x) Ω
  exact (ContDiffOn.sum (fun k _ => (elimination_smooth op hg piv i k).mul (sz k))).sub (ss i 3)

def SolvesAll (G : E → W) (x₀ : E) (ρ s : ℝ) : Prop :=
  ∀ (a : E → ℝ) (H : Tensor),
    ContDiffOn ℝ ord a (Metric.ball x₀ ρ) → (∀ x ∈ Metric.ball x₀ ρ, a x ≠ 0) →
    (∀ i j, ContDiffOn ℝ ord (fun x => H x i j) (Metric.ball x₀ ρ)) →
    (∀ x ∈ Metric.ball x₀ ρ, ∀ i j, H x i j = H x j i) →
    ∃ (V : E → W) (β : E → ℝ), ContDiffOn ℝ ord V (Metric.ball x₀ s) ∧
      ContDiffOn ℝ ord β (Metric.ball x₀ s) ∧
        ∀ x ∈ Metric.ball x₀ s, ∀ i j, firstVariation G V a β x i j = H x i j

theorem of_reduced {G : E → W} {x₀ : E} {ρ s b : ℝ} (sr : s ≤ ρ) (sb : s ≤ b)
    (hg : ContDiffOn ℝ ord G (Metric.ball x₀ ρ)) (piv : ∀ x ∈ Metric.ball x₀ ρ, (pivot G x).det ≠ 0)
    (solve : ∀ f : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (Metric.ball x₀ b)) ∧
        ∀ x ∈ Metric.ball x₀ s, ∀ i, reducedOperator G u x i = f i x) :
    SolvesAll G x₀ ρ s := by
  intro a H ha ap hH symm
  let f (i : Fin 4) (x : E) := reducedForcing G a H x i
  obtain ⟨u,su,eq⟩ := solve f (forcing_smooth Metric.isOpen_ball hg piv ha ap hH)
  have sub := Metric.ball_subset_ball (x := x₀) sr
  have c := (compatible_iff_reduced G u a H (Metric.ball x₀ s)).mpr (fun x hx => funext (eq x hx))
  obtain ⟨V,β,sV,sβ,_,upper⟩ := reconstruct_on Metric.isOpen_ball (hg.mono sub)
    (fun i => (su i).mono (Metric.ball_subset_ball sb)) (ha.mono sub)
    (fun x hx => ap x (sub hx)) (fun i j => (hH i j).mono sub) (fun x hx => piv x (sub hx)) c
  refine ⟨V,β,sV,sβ,?_⟩
  intro x hx i j
  rcases le_total i j with ij | ji
  · exact upper x hx i j ij
  · rw [symm x (sub hx) i j,← upper x hx j i ji]
    unfold firstVariation
    rw [real_inner_comm (directional G i x) (directional G j x)]
    ring

theorem regular {G : E → W} {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ ord G (Metric.ball x₀ ρ)) (piv : ∀ x ∈ Metric.ball x₀ ρ, (pivot G x).det ≠ 0)
    (reg : ∀ η ∈ Sphere, gradient (principalCoefficient G x₀,η) ≠ 0) :
    ∃ s > 0, s ≤ ρ ∧ SolvesAll G x₀ ρ s := by
  have hc := Metric.mem_ball_self (x := x₀) hρ
  obtain ⟨s,hs,sr,solve⟩ := regular_background Metric.isOpen_ball hg piv hc reg hρ
  exact ⟨s,hs,sr,of_reduced sr le_rfl hg piv solve⟩

theorem near_reference {O F α} (ref : Reference O F α) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ Metric.ball (0:E) ρ ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (Metric.ball (0:E) ρ) →
        (∀ x ∈ Metric.ball (0:E) ρ, dist (jet G x) (jet (inChart F) x) < ε) →
          ∃ s > 0, s ≤ ρ ∧ SolvesAll G 0 ρ s := by
  have hn : Sphere.Nonempty := ⟨FrequencyGrid.direction 0,FrequencyGrid.direction_unit 0⟩
  have hz : (0:E) ∉ Sphere := by simp [Sphere,Metric.mem_sphere]
  obtain ⟨ρ,ε,δ,hr,he,hd,sub,stab⟩ := fixed_ball_of_reference ref (isCompact_sphere (0:E) 1) hn hz
  refine ⟨ρ,ε,hr,he,sub,?_⟩
  intro G hg near
  have p (x : E) (hx : x ∈ Metric.ball (0:E) ρ) : (pivot G x).det ≠ 0 := by
    have h := (stab G x hx (near x hx)).1
    exact abs_pos.mp ((div_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_lt h)
  apply regular hr hg p
  intro η hη
  have h0 := Metric.mem_ball_self (x := (0:E)) hr
  exact norm_pos_iff.mp (hd.trans ((stab G 0 h0 (near 0 h0)).2 η hη))

theorem reference_neighborhood : ∃ O F α, Reference O F α ∧
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ Metric.ball (0:E) ρ ⊆ splitChart ⁻¹' O ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (Metric.ball (0:E) ρ) →
        (∀ x ∈ Metric.ball (0:E) ρ, dist (jet G x) (jet (inChart F) x) < ε) →
          ∃ s > 0, s ≤ ρ ∧ SolvesAll G 0 ρ s := by
  obtain ⟨O,F,α,h⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,α,h,near_reference h⟩

end
end Conformal49.LinearizedGeometry
