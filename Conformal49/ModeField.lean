import Conformal49.IntegratedWave

/-! A real smooth field in the original four equations for one complex source
mode. Its defect is exactly the normalized integral of the transport tail. -/
namespace Conformal49.ModeField
open Set Filter Matrix MeasureTheory Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeHierarchy FiniteWaves
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)

def field (data : PhaseSpace → E) (T : ℝ) (l c : ℂ) (n : ℕ) (η : E) (j : Fin 4) (x : E) : ℝ :=
  ((c / l^(n+3)) * CofactorAction.lifted G (fun k => TimeAverage.average T (wave a data l n k)) j (0,(x,η))).re

def error (data : PhaseSpace → E) (T : ℝ) (l : ℂ) (n : ℕ) (p : PhaseSpace) (i : Fin 4) : ℂ :=
  (∫ s in (0:ℝ)..T, residual a (history a data n) l (s,p) i) / l^(n+3)

variable (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {B : Set PhaseSpace} (bo : IsOpen B) {T : ℝ} (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ a.domain)
include op hg piv bo line

theorem field_smooth {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B)
    (l c : ℂ) (n : ℕ) (η : E) (j : Fin 4) :
    ContDiffOn ℝ ord (field a data T l c n η j) {x | (x,η) ∈ B} := by
  let law := a.laws op hg piv
  let U : Set TimePhase := univ ×ˢ B
  have inside (z : TimePhase) (hz : z ∈ U) : z.2.1 ∈ Ω := (law.2.2.2.2 (0,z.2) (line _ hz.2 0 left_mem_uIcc)).1
  have reg (k : Fin 4) := TimeAverage.average_smooth a.openDomain line (smooth_wave a op hg piv si l n k)
  have sm := CofactorAction.smooth_lifted op hg piv (isOpen_univ.prod bo) inside reg j
  have incl : ContDiff ℝ ord (fun x : E => ((0:ℝ),(x,η))) := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul (sm.comp incl.contDiffOn (fun _ hx => ⟨trivial,hx⟩)))

theorem exact_defect {K : Set E} (closed : IsClosed K) {data : PhaseSpace → E}
    (si : ContDiffOn ℝ ord data a.frame.B) (support : ∀ q ∈ a.frame.B, q.1 ∉ K → data q = 0)
    {l : ℂ} (nonzero : l ≠ 0) (c : ℂ) (n : ℕ) {x η : E} (hp : (x,η) ∈ B)
    (late : foot a.chart (T,(x,η)) ∉ K) (i : Fin 4) :
    reducedOperator G (field a data T l c n η) x i =
      (c * (Complex.exp (l * ((η ⬝ᵥ x : ℝ) : ℂ)) * (data (x,η) i : ℂ) + error a data T l n (x,η) i)).re := by
  let law := a.laws op hg piv
  have inside (z : TimePhase) (hz : z ∈ univ ×ˢ B) : z.2.1 ∈ Ω :=
    (law.2.2.2.2 (0,z.2) (line _ hz.2 0 left_mem_uIcc)).1
  have reg (k : Fin 4) := TimeAverage.average_smooth a.openDomain line (smooth_wave a op hg piv si l n k)
  have identity := CofactorAction.realization_scaled op hg piv (isOpen_univ.prod bo) inside
    (fun k => TimeAverage.average T (wave a data l n k)) reg (z := (0,(x,η))) ⟨trivial,hp⟩ i (c/l^(n+3))
  change reducedOperator G (field a data T l c n η) x i = _ at identity
  rw [identity,IntegratedWave.mode a op hg piv bo line closed si support l n hp late i]
  apply congrArg Complex.re
  unfold error
  field_simp
  exact Or.inl (mul_comm _ _)

end
end Conformal49.ModeField
