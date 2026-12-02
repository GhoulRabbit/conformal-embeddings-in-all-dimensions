import Conformal49.ParameterIntegral
import Conformal49.CofactorAction

/-! Time integration commutes exactly with each static physical differential
entry and with its ordered differential cofactor. -/
namespace Conformal49.TimeAverage
open Set Filter Matrix MeasureTheory Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily OscillatoryWords OscillatoryExpansion GeometricCofactor
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

def average (T : ℝ) (f : TimePhase → ℂ) (z : TimePhase) := ParameterIntegral.integral T f z.2

def Static (p : Op) : Prop := ∀ t (z : TimePhase), p.scalar (t,z.2) = p.scalar z ∧ p.vector (t,z.2) = p.vector z

variable {T : ℝ} {U : Set TimePhase} (uo : IsOpen U) {B : Set PhaseSpace} (bo : IsOpen B)
    (line : ∀ p ∈ B, ∀ t ∈ uIcc 0 T, (t,p) ∈ U)
include uo bo line

omit bo in
theorem average_smooth {f : TimePhase → ℂ} (hf : ContDiffOn ℝ ord f U) :
    ContDiffOn ℝ ord (average T f) (univ ×ˢ B) := by
  have sm : ContDiffOn ℝ ord (ParameterIntegral.integral T f) B :=
    fun p hp => (ParameterIntegral.local_data uo hf (line p hp)).1.contDiffWithinAt
  exact sm.comp contDiffOn_snd (fun _ h => h.2)

omit bo uo in
private theorem fixed_time_cont {Z : Type*} [TopologicalSpace Z] {f : TimePhase → Z}
    (hf : ContinuousOn f U) {p : PhaseSpace} (hp : p ∈ B) :
    ContinuousOn (fun t : ℝ => f (t,p)) (uIcc 0 T) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (line p hp)

omit bo in
theorem entry_average (p : Op) (constant : Static p) {f : TimePhase → ℂ} (hf : ContDiffOn ℝ ord f U)
    {z : TimePhase} (hz : z.2 ∈ B) : operate p (average T f) z = average T (operate p f) z := by
  let v := p.vector z
  let b : PhaseSpace := (v,0)
  let d (t : ℝ) := fderiv ℝ f (t,z.2) (spatial v)
  have reg := ParameterIntegral.local_data uo hf (line z.2 hz)
  have sd := reg.1.differentiableAt (by simp [ord])
  have eqn := congrArg (fun L : TimePhase →L[ℝ] ℂ => L (spatial v)) (sd.hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  change fderiv ℝ (average T f) z (spatial v) = fderiv ℝ (ParameterIntegral.integral T f) z.2 b at eqn
  rw [reg.2 b] at eqn
  have df : ContinuousOn (fun w : TimePhase => fderiv ℝ f w (spatial v)) U :=
    ((hf.fderiv_of_isOpen uo (m := ord) (by simp [ord])).clm_apply (contDiffOn_const (c := spatial v))).continuousOn
  have dcont : ContinuousOn d (uIcc 0 T) := fixed_time_cont line df hz
  have fcont := fixed_time_cont line hf.continuousOn hz
  have sub : average T (operate p f) z =
      ∫ s in (0:ℝ)..T, ((p.scalar z : ℂ) * f (s,z.2) + d s) := by
    apply intervalIntegral.integral_congr
    intro s _
    simp only [operate,(constant s z).1,(constant s z).2,d,v]
  rw [sub,intervalIntegral.integral_add ((continuousOn_const (c := (p.scalar z : ℂ))).mul fcont).intervalIntegrable dcont.intervalIntegrable,
    intervalIntegral.integral_const_mul]
  unfold operate
  change _ + fderiv ℝ (average T f) z (spatial v) = _
  rw [eqn]
  rfl

theorem word_average (w : List Op) (stat : ∀ p ∈ w, Static p) (reg : ∀ p ∈ w, p.SmoothOn U)
    {f : TimePhase → ℂ} (hf : ContDiffOn ℝ ord f U) :
    EqOn (OscillatoryExpansion.word w (average T f)) (average T (OscillatoryExpansion.word w f)) (univ ×ˢ B) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons p w ih =>
    intro z hz
    have sr : ∀ a ∈ w, a.SmoothOn U := fun a h => reg _ (List.mem_cons_of_mem _ h)
    have eqn := ih (fun a h => stat _ (List.mem_cons_of_mem _ h)) sr
    have near : OscillatoryExpansion.word w (average T f) =ᶠ[𝓝 z] average T (OscillatoryExpansion.word w f) := by
      filter_upwards [(isOpen_univ.prod bo).mem_nhds hz] with v hv
      exact eqn hv
    have step := entry_average uo line p (stat _ (List.mem_cons_self ..)) (CofactorAction.smooth_word uo w sr hf) hz.2
    change operate p _ z = _
    convert step using 1
    simp only [operate,near.self_of_nhds,near.fderiv_eq]

omit uo bo line in
private theorem term_static (G : E → W) (i j ν : Fin 4) (σ : Perm3) : ∀ p ∈ term G i j ν σ, Static p := by
  intro p h
  simp only [term,minor,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact fun _ _ => ⟨rfl,rfl⟩

omit uo bo line in
private theorem sum_integrals {T : ℝ} (val : Fin 4 → Fin 4 → Perm3 → ℝ → ℂ)
    (reg : ∀ ν j σ, ContinuousOn (val ν j σ) (uIcc 0 T)) :
    (∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3, ∫ s in (0:ℝ)..T, val ν j σ s) =
      ∫ s in (0:ℝ)..T, ∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3, val ν j σ s := by
  have row (ν j : Fin 4) : ContinuousOn (fun t => ∑ σ : Perm3, val ν j σ t) (uIcc 0 T) :=
    continuousOn_finset_sum _ (fun σ _ => reg ν j σ)
  have col (ν : Fin 4) : ContinuousOn (fun t => ∑ j : Fin 4, ∑ σ : Perm3, val ν j σ t) (uIcc 0 T) :=
    continuousOn_finset_sum _ (fun j _ => row ν j)
  rw [intervalIntegral.integral_finset_sum (fun ν _ => (col ν).intervalIntegrable)]
  apply Finset.sum_congr rfl; intro ν _
  rw [intervalIntegral.integral_finset_sum (fun j _ => (row ν j).intervalIntegrable)]
  apply Finset.sum_congr rfl; intro j _
  rw [intervalIntegral.integral_finset_sum (fun σ _ => (reg ν j σ).intervalIntegrable)]

theorem scalarized {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) (inside : ∀ z ∈ U, z.2.1 ∈ Ω)
    (u : Fin 4 → TimePhase → ℂ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U)
    {z : TimePhase} (hz : z.2 ∈ B) (i : Fin 4) :
    ScalarizedEvolution.operator G (fun j => average T (u j)) z i =
      average T (fun q => ScalarizedEvolution.operator G u q i) z := by
  let val (ν j : Fin 4) (σ : Perm3) (s : ℝ) := (weight j ν σ : ℂ) *
    OscillatoryExpansion.word (term G i j ν σ) (u ν) (s,z.2)
  have reg (ν j : Fin 4) (σ : Perm3) : ContinuousOn (val ν j σ) (uIcc 0 T) :=
    continuousOn_const.mul (fixed_time_cont line (CofactorAction.smooth_word uo _ (term_smooth op hg piv inside i j ν σ) (hu ν)).continuousOn hz)
  have single (ν j : Fin 4) (σ : Perm3) : (weight j ν σ : ℂ) *
      OscillatoryExpansion.word (term G i j ν σ) (average T (u ν)) z = ∫ s in (0:ℝ)..T, val ν j σ s := by
    rw [word_average uo bo line _ (term_static G i j ν σ) (term_smooth op hg piv inside i j ν σ) (hu ν)
      (show z ∈ univ ×ˢ B from ⟨trivial,hz⟩)]
    exact (intervalIntegral.integral_const_mul (weight j ν σ : ℂ) _).symm
  calc
    _ = ∑ ν : Fin 4, ∑ j : Fin 4, ∑ σ : Perm3, ∫ s in (0:ℝ)..T, val ν j σ s :=
      Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => single ν j σ
    _ = _ := sum_integrals val reg

end
end Conformal49.TimeAverage
