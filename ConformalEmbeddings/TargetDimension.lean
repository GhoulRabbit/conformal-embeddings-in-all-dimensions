import Conformal49.Lower.TargetDimension
import Schlafli.ConformalTarget

namespace ConformalEmbeddings
open scoped ContDiff BigOperators

/-- Adding a zero Euclidean coordinate preserves both the metric identity and the embedding. -/
theorem target_succ {n N : ℕ} {factor : ℝ → Prop} (h : Schlafli.LocalMetricTarget n N factor) :
    Schlafli.LocalMetricTarget n (N + 1) factor := by
  intro Ω p g hΩ hp hs hpos
  obtain ⟨U, F, a, ho, hu, hsub, hF, ha, hpA, hemb, hgram⟩ := h Ω p g hΩ hp hs hpos
  let inc := Conformal49.Sharpness.extend N
  let drop : (Fin (N + 1) → ℝ) → (Fin N → ℝ) := fun y i => y i.succ
  have inv : Function.LeftInverse drop inc := by
    intro x
    funext i
    rfl
  have hdrop : Continuous drop := continuous_pi fun i => continuous_apply i.succ
  have hi : Topology.IsEmbedding inc := inv.isEmbedding hdrop inc.continuous
  refine ⟨U, inc ∘ F, a, ho, hu, hsub, inc.contDiff.comp_contDiffOn hF, ha, hpA,
    hi.comp hemb, ?_⟩
  intro x hx v w
  have hd := (hF.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_comp x inc.differentiableAt hd, inc.fderiv]
  simpa [inc, Fin.sum_univ_succ, Conformal49.Sharpness.extend] using hgram x hx v w

theorem target_mono {n N M : ℕ} {factor : ℝ → Prop} (hn : N ≤ M)
    (h : Schlafli.LocalMetricTarget n N factor) : Schlafli.LocalMetricTarget n M factor := by
  induction hn with
  | refl => exact h
  | step _ ih => exact target_succ ih

end ConformalEmbeddings
