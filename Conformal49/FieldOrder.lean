import Conformal49.RadialEstimates
import Conformal49.ModeDecay

/-! Uniform growth of every derivative of the actual cofactor solution field.
The order of the field after normalization is zero, at all truncation depths. -/
namespace Conformal49.FieldOrder
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver AmplitudeHierarchy FiniteWaves OscillatoryEstimates RadialEstimates
open OscillatoryWords OscillatoryExpansion GeometricCofactor
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem times_frequency {U : Set D} (uo : IsOpen U) {f : ℝ → D → ℂ} {m : ℕ} (hf : Order U m f) :
    Order U (m+1) (fun r x => frequency r * f r x) := by
  refine ⟨fun r hr => contDiffOn_const.mul (hf.smooth r hr),?_⟩
  intro K co sub s
  obtain ⟨C,nn,bound⟩ := hf.jets K co sub s
  refine ⟨C,nn,?_⟩
  intro r hr x hx
  have h := WaveTail.scaled_norm (((hf.smooth r hr).contDiffAt (uo.mem_nhds (sub hx))).of_le
    (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ s (f r) x) (frequency r)
  rw [norm_frequency (by linarith)] at h
  apply h.trans ((mul_le_mul_of_nonneg_left (bound r hr x hx) (by linarith)).trans_eq ?_)
  rw [show m+1+s = (m+s)+1 by omega,pow_succ]
  ring

theorem divide_frequency {U : Set D} (uo : IsOpen U) {f : ℝ → D → ℂ} (m k : ℕ) (hf : Order U (m+k) f) :
    Order U m (fun r x => (frequency r ^ k)⁻¹ * f r x) := by
  refine ⟨fun r hr => contDiffOn_const.mul (hf.smooth r hr),?_⟩
  intro K co sub s
  obtain ⟨C,nn,bound⟩ := hf.jets K co sub s
  refine ⟨C,nn,?_⟩
  intro r hr x hx
  have h := WaveTail.scaled_norm (((hf.smooth r hr).contDiffAt (uo.mem_nhds (sub hx))).of_le
    (WithTop.coe_le_coe.mpr le_top) : ContDiffAt ℝ s (f r) x) ((frequency r ^ k)⁻¹)
  rw [norm_inv,norm_pow,norm_frequency (by linarith)] at h
  apply h.trans ((mul_le_mul_of_nonneg_left (bound r hr x hx) (by positivity)).trans_eq ?_)
  rw [show m+k+s = (m+s)+k by omega,pow_add]
  field_simp
  ring

theorem plane_order {U : Set TimePhase} (uo : IsOpen U) {S b : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U)
    (hb : ContDiffOn ℝ ord b U) : Order U 0 (fun r => packet (frequency r) S b) := by
  refine ⟨fun r _ => WaveLinearity.packet_smooth hs hb _,?_⟩
  intro K co sub s
  simpa only [Nat.zero_add] using packet_jets uo co sub hs (Complex.ofRealCLM.contDiff.comp_contDiffOn hb) s

theorem entry_order {U : Set TimePhase} (uo : IsOpen U) (p : Op) (sp : p.SmoothOn U)
    {f : ℝ → TimePhase → ℂ} {m : ℕ} (hf : Order U m f) : Order U (m+1) (fun r => operate p (f r)) := by
  let c (z : TimePhase) : ℂ := p.scalar z
  let v (z : TimePhase) := spatial (p.vector z)
  have sc : ContDiffOn ℝ ord c U := Complex.ofRealCLM.contDiff.comp_contDiffOn sp.2
  have sv : ContDiffOn ℝ ord v U := spatial.contDiff.comp_contDiffOn sp.1
  have zeroth := Order.bilinear uo (ContinuousLinearMap.mul ℝ ℂ) (Order.fixed uo sc) hf
  have first := Order.bilinear uo (ContinuousLinearMap.id ℝ (TimePhase →L[ℝ] ℂ)) (hf.derivative uo) (Order.fixed uo sv)
  exact Order.add uo (zeroth.promote (by omega)) (by simpa only [Nat.add_zero] using first)

theorem word_order {U : Set TimePhase} (uo : IsOpen U) (w : List Op) (sw : ∀ p ∈ w, Op.SmoothOn p U)
    {f : ℝ → TimePhase → ℂ} {m : ℕ} (hf : Order U m f) :
    Order U (m+w.length) (fun r => OscillatoryExpansion.word w (f r)) := by
  induction w with
  | nil => exact hf
  | cons p w ih =>
    exact entry_order uo p (sw p (List.mem_cons_self ..)) (ih (fun a h => sw a (List.mem_cons_of_mem _ h)))

theorem lifted_order {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {f : Fin 4 → ℝ → TimePhase → ℂ} {m : ℕ}
    (hf : ∀ j, Order U m (f j)) (j : Fin 4) :
    Order U (m+3) (fun r => CofactorAction.lifted G (fun ν => f ν r) j) := by
  have each (ν : Fin 4) (σ : Perm3) : Order U (m+3) (fun r z => (weight j ν σ : ℂ) *
      OscillatoryExpansion.word (minor G j ν σ) (f ν r) z) := by
    have w := word_order uo (minor G j ν σ)
      (fun p h => term_smooth op hg piv inside 0 j ν σ p (List.mem_cons_of_mem _ h)) (hf ν)
    have h := Order.bilinear uo (ContinuousLinearMap.mul ℝ ℂ)
      (Order.fixed uo (contDiffOn_const (c := (weight j ν σ : ℂ)))) w
    exact (by simpa only [Nat.zero_add] using h)
  exact Order.sum uo Finset.univ _ fun ν _ => Order.sum uo Finset.univ _ fun σ _ => each ν σ

variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} (a : Solver Ω G p₀)
    (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
include op hg piv

theorem wave_order {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B) (n : ℕ) (i : Fin 4) :
    Order a.domain n (fun r => wave a data (frequency r) n i) := by
  have law := a.laws op hg piv
  have one (k : ℕ) : Order a.domain 0 (fun r => plane a (history a data k).1 (frequency r) i) :=
    plane_order a.openDomain law.1 (contDiffOn_pi.mp
      (regular_all a op hg piv isClosed_univ si (fun _ _ off => False.elim (off trivial)) k).1.smooth i)
  induction n with
  | zero => exact one 0
  | succ n ih => exact Order.add a.openDomain (times_frequency a.openDomain ih) ((one _).promote (Nat.zero_le _))

/-- Complex field before multiplication by the input Fourier coefficient and taking real part. -/
def profile (data : PhaseSpace → E) (T : ℝ) (n : ℕ) (j : Fin 4) (r : ℝ) (p : PhaseSpace) : ℂ :=
  (frequency r ^ (n+3))⁻¹ * CofactorAction.lifted G
    (fun k => TimeAverage.average T (wave a data (frequency r) n k)) j (0,p)

theorem profile_order {data : PhaseSpace → E} (si : ContDiffOn ℝ ord data a.frame.B)
    {B : Set PhaseSpace} (bo : IsOpen B) {T : ℝ} (line : ∀ q ∈ B, ∀ t ∈ uIcc 0 T, (t,q) ∈ a.domain)
    (n : ℕ) (j : Fin 4) : Order B 0 (profile a data T n j) := by
  let U : Set TimePhase := univ ×ˢ B
  have ou : IsOpen U := isOpen_univ.prod bo
  have law := a.laws op hg piv
  have inside (z : TimePhase) (hz : z ∈ U) : z.2.1 ∈ Ω :=
    (law.2.2.2.2 (0,z.2) (line _ hz.2 0 left_mem_uIcc)).1
  have av (k : Fin 4) := (wave_order a op hg piv si n k).time_integral a.openDomain bo line
  have liftedInput (k : Fin 4) : Order U n (fun r => TimeAverage.average T (wave a data (frequency r) n k)) :=
    (av k).pullback ou bo contDiffOn_snd (fun _ h => h.2)
  have co := lifted_order op hg piv ou inside liftedInput j
  have cut : Order B (n+3) (fun r p => CofactorAction.lifted G
      (fun k => TimeAverage.average T (wave a data (frequency r) n k)) j (0,p)) :=
    co.pullback bo ou (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨trivial,h⟩)
  exact divide_frequency bo 0 (n+3) (by simpa only [Nat.zero_add] using cut)

end
end Conformal49.FieldOrder
