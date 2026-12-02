import Conformal49.GuardedOperations
import Conformal49.StripEndpointJets
import Conformal49.PrimitiveFamilyJets

/-! Integration and the normalized Volterra solution preserve weighted
derivative bounds on the original time strip. The exponential depends on
the zeroth coefficient norm, independently of the smoothing frequency. -/
namespace Conformal49.GuardedIntegration
open Set Filter TimeIntegration VolterraEquation VolterraSegments PhysicalJetBounds GuardedFamilies
open scoped Interval Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000
variable {ι P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {b : Budget ι} {T : ℝ} {U : Set P} {f : ι → ℝ × P → V}

omit [CompleteSpace V] in
theorem sampled (uo : IsOpen U) (p : Estimates b (fun _ => domain T U) f) :
    Estimates b (fun _ => domain T U) (fun i => samples (f i)) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i => samples_smooth uo (p.smooth i),l,?_⟩
  intro d n S Q q1 test
  obtain ⟨M,mn,prior⟩ := run d n S Q q1 test
  refine ⟨M,mn,?_⟩
  intro i hi z hz
  exact PathJetBounds.samples_bound uo (p.smooth i) hz n _ (mul_nonneg mn (pow_nonneg (zero_le_one.trans (q1 i)) _))
    (fun s => prior i hi _ (segment_mem hz s))

theorem primitive (uo : IsOpen U) (p : Estimates b (fun _ => domain T U) f) :
    Estimates b (fun _ => domain T U) (fun i => RayPrimitive.primitive (f i)) := by
  have dopen : IsOpen (domain T U) := isOpen_Ioo.prod uo
  let L := (ContinuousMap.evalCLM ℝ (M := V) oneTime).comp (integralOp (E := V))
  have avg := (sampled uo p).post (fun _ => dopen) L
  have tim := Estimates.linear_function (b := b) (ContinuousLinearMap.fst ℝ ℝ P) (fun _ => domain T U) T
    (fun _ _ h => abs_le.mpr ⟨h.1.1.le,h.1.2.le⟩)
  apply (tim.smul avg (fun _ => dopen)).congr_on (fun _ => dopen)
  intro i z hz
  change RayPrimitive.primitive (f i) z = z.1 • (∫ s in (0:ℝ)..1, extend (samples (f i) z) s)
  have eqn : (∫ s in (0:ℝ)..1, extend (samples (f i) z) s) = ∫ s in (0:ℝ)..1, f i (s*z.1,z.2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have v : s ∈ Icc (0:ℝ) 1 := by simpa using hs
    unfold extend
    rw [projIcc_of_mem zero_le_one v]
    exact samples_apply (p.smooth i).continuousOn hz ⟨s,v⟩
  rw [eqn,intervalIntegral.smul_integral_comp_mul_right (fun t => f i (t,z.2))]
  simp [RayPrimitive.primitive]


omit [CompleteSpace V] in
theorem coefficients (uo : IsOpen U) {A : ι → ℝ × P → End V} (p : Estimates b (fun _ => domain T U) A) :
    Estimates b (fun _ => domain T U) (fun i => LinearFlowStrip.coeff (A i)) := by
  let t := ContinuousLinearMap.fst ℝ ℝ P
  have tim := Estimates.linear_function (b := b) t (fun _ => domain T U) T
    (fun _ _ h => abs_le.mpr ⟨h.1.1.le,h.1.2.le⟩)
  exact tim.smul (sampled uo p) (fun _ => isOpen_Ioo.prod uo)

theorem fundamental (uo : IsOpen U) {A : ι → ℝ × P → End V} (p : Estimates b (fun _ => domain T U) A) :
    Estimates b (fun _ => domain T U) (fun i => VolterraNorms.resolvent ∘ LinearFlowStrip.coeff (A i)) := by
  have coeff := coefficients uo p
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  obtain ⟨l,run⟩ := coeff.finite
  refine ⟨fun i => StripEndpointJets.resolvent_smooth.comp_contDiffOn (coeff.smooth i),l,?_⟩
  intro d n S Q q1 test
  obtain ⟨B,bn,cap⟩ := run d n S Q q1 test
  choose K kn outer using fun j => VolterraCoefficientJets.resolvent_jets (V := V) j
  let H (j : ℕ) := K j*(Real.exp B)^(j+1)
  have hn (j : ℕ) : 0 ≤ H j := mul_nonneg (kn j) (pow_nonneg (Real.exp_pos _).le _)
  refine ⟨GuardedComposition.constant H (fun _ => B) n,GuardedComposition.constant_nonneg hn (fun _ => bn) n,?_⟩
  intro i hi z hz
  have size : ‖LinearFlowStrip.coeff (A i) z‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero,Nat.zero_sub,pow_zero,mul_one] using cap i hi 0 (Nat.zero_le n) z hz
  exact GuardedComposition.at_fixed_outer StripEndpointJets.resolvent_smooth.contDiffAt
    ((coeff.smooth i).contDiffAt (opn.mem_nhds hz)) n d (q1 i) hn (fun _ => bn)
    (fun j _ => (outer j _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr size) _) (kn j)))
    (fun j hj => cap i hi j hj z hz)

theorem endpoint (uo : IsOpen U) {A : ι → ℝ × P → End V} {v : ι → P → V}
    (p : Estimates b (fun _ => domain T U) A) (q : Estimates b (fun _ => U) v) :
    Estimates b (fun _ => domain T U) (fun i => LinearFlowStrip.endpoint (A i) (v i)) := by
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  have initial := q.pre_linear (U := fun _ => domain T U) (fun _ => uo) (ContinuousLinearMap.snd ℝ ℝ P) (fun _ _ h => h.2)
  have path := initial.post (fun _ => opn) (constantPath : V →L[ℝ] Paths V)
  exact ((fundamental uo p).apply path (fun _ => opn)).post (fun _ => opn) (ContinuousMap.evalCLM ℝ (M := V) oneTime)

end
end Conformal49.GuardedIntegration
