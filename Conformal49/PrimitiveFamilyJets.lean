import Conformal49.FamilyOperations
import Conformal49.PathJetBounds

/-! Integration on each complete time segment preserves uniform
finite-order estimates on the original open strip. -/
namespace Conformal49.PrimitiveFamilyJets
open Set Filter FiniteFamilyBounds TimeIntegration VolterraSegments PhysicalJetBounds
open scoped Interval Topology ContDiff
noncomputable section
variable {ι P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {b : Budget ι} {T : ℝ} {U : Set P} {f : ι → ℝ × P → V}

omit [CompleteSpace V] in
theorem sampled (uo : IsOpen U) (p : Estimates b (domain T U) f) :
    Estimates b (domain T U) (fun i => samples (f i)) := by
  refine ⟨fun i => samples_smooth uo (p.smooth i),fun n => transform (p.orders n) ?_⟩
  intro M mn
  refine ⟨M,mn,?_⟩
  intro i prior k hk z hz
  exact PathJetBounds.samples_bound uo (p.smooth i) hz k M mn (fun s => prior k hk _ (segment_mem hz s))

theorem primitive (uo : IsOpen U) (p : Estimates b (domain T U) f) :
    Estimates b (domain T U) (fun i => RayPrimitive.primitive (f i)) := by
  have dopen : IsOpen (domain T U) := isOpen_Ioo.prod uo
  let L := (ContinuousMap.evalCLM ℝ (M := V) oneTime).comp (integralOp (E := V))
  have avg := (sampled uo p).post dopen L
  have tim := Estimates.linear_function (b := b) (ContinuousLinearMap.fst ℝ ℝ P) (domain T U) T
    (fun _ h => abs_le.mpr ⟨h.1.1.le,h.1.2.le⟩)
  apply (tim.smul avg dopen).congr_on dopen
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

end
end Conformal49.PrimitiveFamilyJets
