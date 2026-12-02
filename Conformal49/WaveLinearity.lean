import Conformal49.CofactorAction

/-! Linearity of each physical differential word and of the full time evolution. -/
namespace Conformal49.WaveLinearity
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily OscillatoryWords OscillatoryExpansion GeometricCofactor
open scoped Topology ContDiff
noncomputable section

theorem packet_smooth {U : Set TimePhase} {S u : TimePhase → ℝ} (s : ContDiffOn ℝ ord S U)
    (v : ContDiffOn ℝ ord u U) (l : ℂ) : ContDiffOn ℝ ord (packet l S u) U :=
  (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn s)).cexp.mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn v)

theorem word_linear {U : Set TimePhase} (uo : IsOpen U) (w : List Op) (sw : ∀ p ∈ w, p.SmoothOn U)
    {u v : TimePhase → ℂ} (hu : ContDiffOn ℝ ord u U) (hv : ContDiffOn ℝ ord v U) (c : ℂ) :
    EqOn (OscillatoryExpansion.word w (fun z => c*u z + v z))
      (fun z => c*OscillatoryExpansion.word w u z + OscillatoryExpansion.word w v z) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons p w ih =>
    have sub : ∀ q ∈ w, Op.SmoothOn q U := fun q h => sw _ (List.mem_cons_of_mem _ h)
    intro z hz
    have n := uo.mem_nhds hz
    have dh := ((CofactorAction.smooth_word uo w sub hu).contDiffAt n).differentiableAt (by simp [ord])
    have dk := ((CofactorAction.smooth_word uo w sub hv).contDiffAt n).differentiableAt (by simp [ord])
    let f := OscillatoryExpansion.word w u
    let g := OscillatoryExpansion.word w v
    have same : OscillatoryExpansion.word w (fun z => c*u z+v z) =ᶠ[𝓝 z] fun q => c*f q+g q := by
      filter_upwards [n] with y hy
      exact ih sub hy
    have deriv := ((dh.hasFDerivAt.const_mul c).add dk.hasFDerivAt).fderiv
    change fderiv ℝ (fun q => c*f q + g q) z = _ at deriv
    simp only [OscillatoryExpansion.word,operate,same.self_of_nhds,same.fderiv_eq,deriv,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    dsimp only [f,g]
    ring

def evolution (G : E → W) (l : ℂ) (u : Fin 4 → TimePhase → ℂ) (z : TimePhase) (i : Fin 4) :=
  ScalarizedEvolution.operator G u z i + l^3 * fderiv ℝ (u i) z (1,0)

theorem linear {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {u v : Fin 4 → TimePhase → ℂ}
    (hu : ∀ j, ContDiffOn ℝ ord (u j) U) (hv : ∀ j, ContDiffOn ℝ ord (v j) U)
    (c l : ℂ) {z : TimePhase} (hz : z ∈ U) (i : Fin 4) :
    evolution G l (fun j q => c*u j q+v j q) z i = c * evolution G l u z i + evolution G l v z i := by
  have identity : ScalarizedEvolution.operator G (fun j q => c*u j q+v j q) z i =
      c*ScalarizedEvolution.operator G u z i + ScalarizedEvolution.operator G v z i := by
    change (∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3, (weight j ν σ : ℂ) *
      OscillatoryExpansion.word (term G i j ν σ) (fun q => c*u ν q+v ν q) z) =
      c*(∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3, (weight j ν σ : ℂ) * OscillatoryExpansion.word (term G i j ν σ) (u ν) z) +
      (∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3, (weight j ν σ : ℂ) * OscillatoryExpansion.word (term G i j ν σ) (v ν) z)
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ν _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro σ _
    rw [word_linear uo _ (term_smooth op hg piv inside i j ν σ) (hu ν) (hv ν) c hz]
    ring
  have d := (((hu i).contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  have e := (((hv i).contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  simp only [evolution,identity,((d.const_mul c).add e).fderiv,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end
end Conformal49.WaveLinearity
