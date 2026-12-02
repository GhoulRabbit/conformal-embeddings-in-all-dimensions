import Conformal49.OscillatoryEstimates
import Conformal49.FiniteWaves

/-! All derivatives of the actual residual have uniform radial-frequency
bounds on a compact subset of the fixed transport chart. -/
namespace Conformal49.WaveTail
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeJets AmplitudeHierarchy FiniteWaves OscillatoryEstimates
open ReferenceRays (PhaseSpace)
open scoped Topology ContDiff
noncomputable section

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem scaled_norm {f : D → ℂ} {n : ℕ} {x : D} (hf : ContDiffAt ℝ n f x) (c : ℂ) :
    ‖iteratedFDeriv ℝ n (fun y => c * f y) x‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ n f x‖ := by
  change ‖iteratedFDeriv ℝ n (fun y => c • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hf]
  exact ContinuousMultilinearMap.opNorm_smul_le c _

def quadratic (S : D → ℝ) (u v w : D → ℂ) (r : ℝ) (x : D) :=
  oscillation r (S x) * (frequency r ^ 2 * u x + frequency r * v x + w x)

theorem quadratic_jets {U K : Set D} (uo : IsOpen U) (compact : IsCompact K) (sub : K ⊆ U)
    {S : D → ℝ} (hs : ContDiffOn ℝ ∞ S U) {u v w : D → ℂ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (hw : ContDiffOn ℝ ∞ w U) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ s (quadratic S u v w r) x‖ ≤ C * r^(s+2) := by
  obtain ⟨A,apos,a⟩ := packet_jets uo compact sub hs hu s
  obtain ⟨B,bpos,b⟩ := packet_jets uo compact sub hs hv s
  obtain ⟨C,cpos,c⟩ := packet_jets uo compact sub hs hw s
  refine ⟨A+B+C,by positivity,?_⟩
  intro r hr x hx
  have rn : 0 ≤ r := by linarith
  let pack (f : D → ℂ) (y : D) := oscillation r (S y) * f y
  let l := frequency r
  have osc : ContDiff ℝ ∞ (oscillation r) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have reg {f : D → ℂ} (h : ContDiffOn ℝ ∞ f U) : ContDiffAt ℝ s (pack f) x :=
    (((osc.comp_contDiffOn hs).mul h).contDiffAt (uo.mem_nhds (sub hx))).of_le (WithTop.coe_le_coe.mpr le_top)
  have identity : quadratic S u v w r = fun y => (l^2 * pack u y + l * pack v y) + pack w y := by
    funext y
    dsimp only [quadratic,pack,l]
    ring
  have da := (reg hu).const_smul (l^2)
  have db := (reg hv).const_smul l
  change ContDiffAt ℝ s (fun y => l^2 * pack u y) x at da
  change ContDiffAt ℝ s (fun y => l * pack v y) x at db
  rw [identity,iteratedFDeriv_add_apply' (da.add db) (reg hw),iteratedFDeriv_add_apply' da db]
  apply (norm_add_le _ _).trans
  apply (add_le_add_right (norm_add_le _ _) _).trans
  apply (add_le_add_right (add_le_add (scaled_norm (reg hu) (l^2)) (scaled_norm (reg hv) l)) _).trans
  rw [norm_pow,show ‖l‖ = r from norm_frequency rn]
  calc
    _ ≤ r^2*(A*r^s) + r*(B*r^s) + C*r^s :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (a r hr x hx) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (b r hr x hx) rn)) (c r hr x hx)
    _ ≤ r^2*(A*r^s) + r^2*(B*r^s) + r^2*(C*r^s) := by
      have h₁ : r ≤ r^2 := le_self_pow₀ hr (by decide)
      have h₂ : 1 ≤ r^2 := one_le_pow₀ hr
      exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) _)
        ((le_mul_of_one_le_left (by positivity) h₂))
    _ = _ := by rw [pow_add]; ring

variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)

include op hg piv in
theorem residual_jets {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B)
    {K : Set TimePhase} (compact : IsCompact K) (sub : K ⊆ a.domain) (n s : ℕ) (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ s (fun z => residual a (history a data n) (frequency r) z i) x‖ ≤ C * r^(s+2) := by
  let law := a.laws op hg piv
  let h := history a data n
  have reg : RegularHistory a univ h := regular_all a op hg piv isClosed_univ si
    (fun _ _ off => False.elim (off trivial)) n
  let P (m : ℕ) (v : Amplitude) (z : TimePhase) : ℂ := (part G (phase a.chart) m v z i : ℂ)
  have sp (m : ℕ) (v : Amplitude) (sv : ContDiffOn ℝ ord v a.domain) : ContDiffOn ℝ ord (P m v) a.domain :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp
      (smooth_part op hg piv a.openDomain (fun q hq => (law.2.2.2.2 q hq).1) law.1 m sv) i)
  exact quadratic_jets a.openDomain compact sub law.1
    (((sp 2 h.1 reg.1.smooth).add (sp 1 h.2.1 reg.2.1.smooth)).add (sp 0 h.2.2 reg.2.2.smooth))
    ((sp 1 h.1 reg.1.smooth).add (sp 0 h.2.1 reg.2.1.smooth)) (sp 0 h.1 reg.1.smooth) s

end
end Conformal49.WaveTail
