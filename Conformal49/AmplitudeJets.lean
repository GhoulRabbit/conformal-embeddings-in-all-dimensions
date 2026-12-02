import Conformal49.ScalarizedEvolution

/-! Smoothness and support of every differential coefficient in the amplitude hierarchy. -/
namespace Conformal49.AmplitudeJets
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily OscillatoryWords OscillatoryExpansion GeometricCofactor
open scoped Topology ContDiff
noncomputable section

abbrev Amplitude := TimePhase → E

def part (G : E → W) (S : TimePhase → ℝ) (n : ℕ) (v : Amplitude) (z : TimePhase) (i : Fin 4) :=
  ScalarizedEvolution.coefficient G S (fun j q => v q j) n i z

theorem smooth_part {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U)
    (n : ℕ) {v : Amplitude} (hv : ContDiffOn ℝ ord v U) :
    ContDiffOn ℝ ord (part G S n v) U :=
  contDiffOn_pi.mpr fun i => ScalarizedEvolution.smooth_coefficient op hg piv uo inside hs (contDiffOn_pi.mp hv) n i

private theorem local_apply (p : Op) {z : TimePhase} {v : TimePhase → ℝ}
    (hv : v =ᶠ[𝓝 z] fun _ => 0) : p.apply v =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [hv,hv.fderiv (𝕜 := ℝ)] with q val der
  simp [Op.apply,val,der]

private theorem local_coeff (w : List Op) (S : TimePhase → ℝ) {z : TimePhase} {v : TimePhase → ℝ}
    (hv : v =ᶠ[𝓝 z] fun _ => 0) (n : ℕ) : coeff w S v n =ᶠ[𝓝 z] fun _ => 0 := by
  induction w generalizing n with
  | nil => cases n <;> first | exact hv | exact Filter.EventuallyEq.rfl
  | cons p w ih =>
    cases n with
    | zero => exact local_apply p (ih 0)
    | succ n =>
      filter_upwards [local_apply p (ih (n+1)),ih n] with q h₁ h₂
      simp only [coeff,h₁,h₂,mul_zero,add_zero]

theorem zero_part (G : E → W) (S : TimePhase → ℝ) (n : ℕ) {v : Amplitude} {z : TimePhase}
    (hv : v =ᶠ[𝓝 z] fun _ => 0) : part G S n v z = 0 := by
  funext i
  change (∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3,
    weight j ν σ * coeff (term G i j ν σ) S (fun k => v k ν) n z) = 0
  apply Finset.sum_eq_zero; intro ν _
  apply Finset.sum_eq_zero; intro j _
  apply Finset.sum_eq_zero; intro σ _
  have data : (fun k => v k ν) =ᶠ[𝓝 z] fun _ => 0 := hv.mono fun q hq => congrFun hq ν
  rw [(local_coeff (term G i j ν σ) S data n).self_of_nhds,mul_zero]

end
end Conformal49.AmplitudeJets
