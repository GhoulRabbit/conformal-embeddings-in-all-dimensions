import Conformal49.TimeAverage
import Conformal49.FiniteWaves

/-! Integration of the geometric evolution identity. Both sides now refer to
the stationary PDE, with the two endpoint values in the source. -/
namespace Conformal49.IntegratedWave
open Set Filter Matrix MeasureTheory Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeHierarchy FiniteWaves GeometricCofactor
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

theorem smooth_operator {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {u : Fin 4 → TimePhase → ℂ} (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    (i : Fin 4) : ContDiffOn ℝ ord (fun q => ScalarizedEvolution.operator G u q i) U := by
  change ContDiffOn ℝ ord (fun z => ∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3,
    (weight j ν σ : ℂ) * OscillatoryExpansion.word (term G i j ν σ) (u ν) z) U
  apply ContDiffOn.sum; intro ν _
  apply ContDiffOn.sum; intro j _
  apply ContDiffOn.sum; intro σ _
  exact contDiffOn_const.mul (CofactorAction.smooth_word uo _ (term_smooth op hg piv inside i j ν σ) (hu ν))

theorem stationary {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {B : Set PhaseSpace} (bo : IsOpen B) {T : ℝ}
    (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ U)
    (u : Fin 4 → TimePhase → ℂ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    (l : ℂ) {p : PhaseSpace} (hp : p ∈ B) (i : Fin 4) :
    ScalarizedEvolution.operator G (fun j => TimeAverage.average T (u j)) (0,p) i +
      l^3 * (u i (T,p) - u i (0,p)) =
      ∫ s in (0:ℝ)..T, WaveLinearity.evolution G l u (s,p) i := by
  let A (s : ℝ) := ScalarizedEvolution.operator G u (s,p) i
  let d (s : ℝ) := fderiv ℝ (u i) (s,p) (1,0)
  have path : Continuous (fun t : ℝ => (t,p)) := continuous_id.prodMk continuous_const
  have acont : ContinuousOn A (uIcc 0 T) :=
    (smooth_operator op hg piv uo inside hu i).continuousOn.comp path.continuousOn (line p hp)
  have dc : ContinuousOn (fun q : TimePhase => fderiv ℝ (u i) q (1,0)) U :=
    (((hu i).fderiv_of_isOpen uo (m := ord) (by simp [ord])).clm_apply (contDiffOn_const (c := ((1,0) : TimePhase)))).continuousOn
  have dcont : ContinuousOn d (uIcc 0 T) := dc.comp path.continuousOn (line p hp)
  have endpoint : (∫ s in (0:ℝ)..T, d s) = u i (T,p) - u i (0,p) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u i (s,p)) (f' := d) (fun t ht =>
      Patch.time_direction (z := (t,p)) (((hu i).contDiffAt (uo.mem_nhds (line p hp t ht))).differentiableAt (by simp [ord]))) dcont.intervalIntegrable
  rw [TimeAverage.scalarized uo bo line op hg piv inside u hu (z := (0,p)) hp i,← endpoint]
  change (∫ s in (0:ℝ)..T, A s) + l^3 * (∫ s in (0:ℝ)..T, d s) = ∫ s in (0:ℝ)..T, A s + l^3 * d s
  rw [intervalIntegral.integral_add acont.intervalIntegrable (continuousOn_const.mul dcont).intervalIntegrable,
    intervalIntegral.integral_const_mul]

variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {B : Set PhaseSpace} (bo : IsOpen B) {T : ℝ} (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ a.domain)
include op hg piv bo line

theorem mode {K : Set E} (closed : IsClosed K) {data : PhaseSpace → E}
    (si : ContDiffOn ℝ ord data a.frame.B) (support : ∀ q ∈ a.frame.B, q.1 ∉ K → data q = 0)
    (l : ℂ) (n : ℕ) {p : PhaseSpace} (hp : p ∈ B) (late : foot a.chart (T,p) ∉ K) (i : Fin 4) :
    ScalarizedEvolution.operator G (fun j => TimeAverage.average T (wave a data l n j)) (0,p) i =
      l^(n+3) * (Complex.exp (l * ((p.2 ⬝ᵥ p.1 : ℝ) : ℂ)) * (data p i : ℂ)) +
        ∫ s in (0:ℝ)..T, residual a (history a data n) l (s,p) i := by
  have law := a.laws op hg piv
  have first := line p hp 0 left_mem_uIcc
  have last := line p hp T right_mem_uIcc
  have eqn := stationary op hg piv a.openDomain (fun z hz => (law.2.2.2.2 z hz).1) bo line
    (wave a data l n) (smooth_wave a op hg piv si l n) l hp i
  have source : (∫ s in (0:ℝ)..T, WaveLinearity.evolution G l (wave a data l n) (s,p) i) =
      ∫ s in (0:ℝ)..T, residual a (history a data n) l (s,p) i :=
    intervalIntegral.integral_congr fun t ht => residual_identity a op hg piv si l n (line p hp t ht) i
  rw [source,outside a op hg piv closed si support l n last late i,initial a data l n first i,
    (law.2.2.2.1 p first).1,zero_sub] at eqn
  rw [pow_add]
  linear_combination eqn

end
end Conformal49.IntegratedWave
