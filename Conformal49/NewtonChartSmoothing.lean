import Conformal49.NewtonSynthesis
import Conformal49.ScaledJets

/-! Fourier smoothing of functions defined on one physical ball. One chart
works for every function, derivative order, and frequency cutoff. -/
namespace Conformal49.NewtonChartSmoothing
open Set Filter Metric TorusFourier FrequencyGrid NewtonSpectrum NewtonSynthesis
open PhysicalJetBounds FiniteDepthSummation
open scoped ContDiff Topology
noncomputable section
variable {b : ℝ} (d : BallChart.Chart 0 b)

def field (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) : TorusFourier.Field :=
  ⟨fun z => (f (d.pos z) : ℂ), Complex.continuous_ofReal.comp
    (sf.continuousOn.comp_continuous d.continuous d.inside)⟩

theorem regular (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) :
    ContDiff ℝ ∞ (field d f sf ∘ descend) :=
  Complex.ofRealCLM.contDiff.comp (sf.comp_contDiff d.smooth (fun x => d.inside (descend x)))

def modes (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) := coeff (field d f sf)
def filtered (T : ℝ) (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) :=
  synth (keep T (modes d f sf))
def remainder (T : ℝ) (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) :=
  synth (drop T (modes d f sf))

theorem core : ∃ r > 0, r ≤ b ∧ ∀ x ∈ ball 0 r, d.pos (descend x) = x := by
  have bp : 0 < b := pos_of_mem_ball (d.inside (descend 0))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp d.identity_near
  exact ⟨min r b,lt_min rp bp,min_le_right ..,fun _ hx => sub (ball_subset_ball (min_le_left ..) hx)⟩

theorem split_on {r : ℝ} (hc : ∀ x ∈ ball 0 r, d.pos (descend x) = x)
    (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) {T : ℝ} (cut : 1 ≤ T) :
    ContDiff ℝ ∞ (filtered d T f sf) ∧ ContDiff ℝ ∞ (remainder d T f sf) ∧
      EqOn (fun x => filtered d T f sf x + remainder d T f sf x) f (ball 0 r) := by
  obtain ⟨a,z,e⟩ := decomposition (field d f sf) (regular d f sf) cut
  refine ⟨NewtonSynthesis.smooth a,NewtonSynthesis.smooth z,?_⟩
  intro x hx
  exact (e x).trans (congrArg f (hc x hx))

theorem low (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b)) {T B : ℝ}
    (cut : 1 ≤ T) (bn : 0 ≤ B) (bd : ∀ x ∈ ball 0 b, ‖f x‖ ≤ B) (s : ℕ) :
    grade s (keep T (modes d f sf)) ≤ (B*T^(s+8))*latticeMass ∧
      ∀ x, ‖iteratedFDeriv ℝ s (filtered d T f sf) x‖ ≤ 4^s*((B*T^(s+8))*latticeMass) := by
  have cap : ‖field d f sf‖ ≤ B := (ContinuousMap.norm_le _ bn).mpr (fun z => by
    change ‖(f (d.pos z) : ℂ)‖ ≤ B
    simpa only [Complex.norm_real] using bd _ (d.inside z))
  have bound (j : ℕ) := retained cut bn (fun k => (coeff_sup (field d f sf) k).trans cap) j
  exact ⟨(bound s).2,fun x => (NewtonSynthesis.jets (fun j => (bound j).1) s x).trans
    (mul_le_mul_of_nonneg_left (bound s).2 (by positivity))⟩

theorem high (s m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → ℝ) (sf : ContDiffOn ℝ ∞ f (ball 0 b))
    {T H : ℝ}, 1 ≤ T → 0 ≤ H → JetsOn (ball 0 b) f (s+m+8) H →
      ∀ x, ‖iteratedFDeriv ℝ s (remainder d T f sf) x‖ ≤ C*H/T^m := by
  let j := s+m+8
  obtain ⟨P,pn,pull⟩ := PhysicalJetBounds.pullback (V := ℝ) isOpen_ball d.pos d.smooth d.inside j
  let A := ‖Complex.ofRealCLM‖*P
  have an : 0 ≤ A := mul_nonneg (norm_nonneg _) pn
  have lm := latticeMass_nonneg
  refine ⟨4^s*A*latticeMass,by positivity,?_⟩
  intro f sf T H t1 hn high x
  have localReg := sf.comp_contDiff d.smooth (fun x => d.inside (descend x))
  have v := pull f H hn sf high
  have cv : JetsOn univ (field d f sf ∘ descend) j (A*H) := by
    intro k hk y _
    change ‖iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ (f ∘ d.pos ∘ descend)) y‖ ≤ A*H
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left localReg.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    exact (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul_of_nonneg_left (v k hk y (mem_univ _)) (norm_nonneg _)).trans_eq (mul_assoc ..).symm)
  have coef := from_function (field d f sf) (regular d f sf) (mul_nonneg an hn) cv
  have tail := discarded t1 (mul_nonneg an hn) s m coef
  have reg := (decomposition (field d f sf) (regular d f sf) t1).2.1
  exact (NewtonSynthesis.jets reg s x).trans
    ((mul_le_mul_of_nonneg_left tail.2 (show (0:ℝ) ≤ 4^s by positivity)).trans_eq (by ring))

end
end Conformal49.NewtonChartSmoothing
