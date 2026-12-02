import Conformal49.NewtonSpectrum

/-! Real synthesis on the four-dimensional torus, including the zero mode.
The smoothing error is the actual difference from the given function. -/
namespace Conformal49.NewtonSynthesis
open Set Filter Metric Matrix TorusFourier FrequencyGrid NewtonSpectrum OscillatoryEstimates
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 700000

def phase (k : Mode) : X →L[ℝ] ℝ := ∑ j, angular k j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j
private theorem evaluate (k : Mode) (x : X) : phase k x = angular k ⬝ᵥ x := by
  simp [phase,dotProduct,ContinuousLinearMap.sum_apply]

private theorem phase_norm (k : Mode) : ‖phase k‖ ≤ 4*radius k := by
  apply (phase k).opNorm_le_bound (mul_nonneg (by norm_num) (radius_pos _).le)
  intro x
  rw [evaluate]
  calc
    ‖angular k ⬝ᵥ x‖ ≤ ∑ i, ‖angular k i*x i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, radius k*‖x‖ := Finset.sum_le_sum (fun i _ => by
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans (le_max_right ..)) (norm_le_pi_norm x i)
        (norm_nonneg _) (radius_pos _).le)
    _ = _ := by simp; ring

def character (k : Mode) : X → ℂ := oscillation 1 ∘ phase k
theorem character_smooth (k : Mode) : ContDiff ℝ ∞ (character k) :=
  ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp : ContDiff ℝ ∞ (oscillation 1)).comp (phase k).contDiff

theorem character_eq (k : Mode) (x : X) : character k x = UnitAddTorus.mFourier k (descend x) := by
  simp only [character,Function.comp_apply,evaluate,TorusFourier.character,oscillation,frequency,
    Complex.ofReal_one,one_mul]

theorem character_jets (k : Mode) (s : ℕ) (x : X) : ‖iteratedFDeriv ℝ s (character k) x‖ ≤ (4*radius k)^s := by
  have so : ContDiff ℝ ∞ (oscillation 1) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have bd := InverseJetBounds.pull_linear isOpen_univ so.contDiffOn (phase k) s (mem_univ (phase k x))
  rw [oscillator_jets zero_le_one,one_pow,one_mul] at bd
  exact bd.trans (pow_le_pow_left₀ (phase k).opNorm_nonneg (phase_norm k) _)

def term (c : Mode → ℂ) (k : Mode) (x : X) := (c k*character k x).re
def synth (c : Mode → ℂ) (x : X) := ∑' k, term c k x
def Rapid (c : Mode → ℂ) := ∀ s : ℕ, Summable (mass s c)

private theorem term_smooth (c : Mode → ℂ) (k : Mode) : ContDiff ℝ ∞ (term c k) :=
  (SeriesOperator.realWeight (c k)).contDiff.comp (character_smooth k)

theorem term_jets (c : Mode → ℂ) (s : ℕ) (k : Mode) (x : X) :
    ‖iteratedFDeriv ℝ s (term c k) x‖ ≤ 4^s*mass s c k := by
  apply (SeriesOperator.weighted_jets (character_smooth k).contDiffAt s (c k)).trans
  calc
    _ ≤ ‖c k‖*(4*radius k)^s := mul_le_mul_of_nonneg_left (character_jets k s x) (norm_nonneg _)
    _ = _ := by simp only [mass,mul_pow]; ring

theorem smooth {c : Mode → ℂ} (rapid : Rapid c) : ContDiff ℝ ∞ (synth c) := by
  apply contDiff_infty.mpr
  intro n
  exact contDiffOn_univ.mp (LocalSeriesFinite.regular isOpen_univ isPreconnected_univ
    (fun k => (term_smooth c k).contDiffOn) (N := n) (fun s _ => (rapid s).mul_left (4^s))
    (fun s _ k x _ => term_jets c s k x))

theorem jets {c : Mode → ℂ} (rapid : Rapid c) (s : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ s (synth c) x‖ ≤ 4^s*grade s c := by
  have e := LocalSeriesFinite.jet_bound isOpen_univ isPreconnected_univ (fun k => (term_smooth c k).contDiffOn)
    (N := s) (fun j _ => (rapid j).mul_left (4^j)) (fun j _ k y _ => term_jets c j k y) le_rfl (mem_univ x)
  exact e.trans_eq tsum_mul_left

private theorem has_terms {c : Mode → ℂ} (r : Rapid c) (x : X) : Summable (fun k => term c k x) := by
  apply Summable.of_norm_bounded _ (r 0)
  intro k
  simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using term_jets c 0 k x

theorem decomposition (f : TorusFourier.Field) (sf : ContDiff ℝ ∞ (f ∘ descend)) {T : ℝ} (t1 : 1 ≤ T) :
    Rapid (keep T (coeff f)) ∧ Rapid (drop T (coeff f)) ∧
      ∀ x, synth (keep T (coeff f)) x+synth (drop T (coeff f)) x = (f (descend x)).re := by
  have kreg (s : ℕ) := (retained t1 (norm_nonneg f) (coeff_sup f) s).1
  have dreg (s : ℕ) : Summable (mass s (drop T (coeff f))) := by
    obtain ⟨B,bn,bd⟩ := RapidFourier.coefficient_bound f sf (s+0+8)
    exact (discarded t1 bn s 0 bd).1
  refine ⟨kreg,dreg,?_⟩
  intro x
  rw [synth,synth,←(has_terms kreg x).tsum_add (has_terms dreg x)]
  have e := ((RapidFourier.inversion f sf x).mapL Complex.reCLM).tsum_eq
  refine (tsum_congr (fun k => ?_)).trans e
  simp only [term,character_eq,←Complex.add_re,←add_mul,NewtonSpectrum.split]
  rfl

end
end Conformal49.NewtonSynthesis
