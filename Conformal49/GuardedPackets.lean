import Conformal49.GuardedWaveOperations
import Conformal49.GuardedHierarchy
import Conformal49.FieldOrder

/-! The actual oscillatory waves, three-term residual and physical solution
profiles have uniform two-scale estimates through every finite expansion. -/
namespace Conformal49.GuardedPackets
open Set Filter Metric Matrix GuardedFamilies GuardedWaves BackgroundChartFamily
open Schlafli.FourDimReconstruction Schlafli.FourSymbolStability HamiltonFamily HamiltonJacobi
open OscillatoryWords OscillatoryExpansion GeometricCofactor OscillatoryEstimates
open ReferenceRays (PhaseSpace)
open AmplitudeHierarchy (history)
open FiniteWaves (wave plane residual)
open GuardedChart (Fixed)
open scoped ContDiff Topology Interval
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
variable {ι : Type} {B : Budget ι} {U : ι → Set TimePhase}

theorem plane_order {S v : ι → TimePhase → ℝ} (uo : ∀ i, IsOpen (U i))
    (hs : Estimates B U S) (hv : Estimates B U v) :
    Order B U 0 (fun i r => packet (frequency r) (S i) (v i)) :=
  Order.bilinear_fixed (hv.post uo Complex.ofRealCLM) (Order.oscillation hs uo) uo (ContinuousLinearMap.mul ℝ ℂ).flip

theorem entry_order (uo : ∀ i, IsOpen (U i)) {p : ι → Op} (sp : GuardedWords.Controlled (b := B) (U := U) p)
    {f : ι → ℝ → TimePhase → ℂ} {m : ℕ} (hf : Order B U m f) :
    Order B U (m+1) (fun i r => operate (p i) (f i r)) := by
  have low := Order.bilinear_fixed (sp.scalar.post uo Complex.ofRealCLM) hf uo (ContinuousLinearMap.mul ℝ ℂ)
  have high := Order.bilinear_fixed (sp.vector.post uo spatial) (hf.derivative uo) uo
    (ContinuousLinearMap.id ℝ (TimePhase →L[ℝ] ℂ)).flip
  exact (low.promote (Nat.le_succ m)).add high uo

theorem word_order (uo : ∀ i, IsOpen (U i)) (w : List (ι → Op))
    (hw : ∀ p ∈ w, GuardedWords.Controlled (b := B) (U := U) p)
    {f : ι → ℝ → TimePhase → ℂ} {m : ℕ} (hf : Order B U m f) :
    Order B U (m+w.length) (fun i r => OscillatoryExpansion.word (w.map fun p => p i) (f i r)) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact entry_order uo (hw p (List.mem_cons_self ..)) (ih (fun q h => hw q (List.mem_cons_of_mem _ h)))

theorem lifted_order {G : ι → E → W} (uo : ∀ i, IsOpen (U i))
    (entries : ∀ j k, GuardedWords.Controlled (b := B) (U := U) (fun i => OperatorEntries.entry (G i) j k))
    {f : Fin 4 → ι → ℝ → TimePhase → ℂ} {m : ℕ} (hf : ∀ k, Order B U m (f k)) (j : Fin 4) :
    Order B U (m+3) (fun i r => CofactorAction.lifted (G i) (fun k => f k i r) j) := by
  apply Order.sum Finset.univ _ uo
  intro ν _
  apply Order.sum Finset.univ _ uo
  intro σ _
  let entry (j k : Fin 4) := fun i => OperatorEntries.entry (G i) j k
  let w := [entry (ν.succAbove (σ 0)) (j.succAbove 0),entry (ν.succAbove (σ 1)) (j.succAbove 1),
    entry (ν.succAbove (σ 2)) (j.succAbove 2)]
  have all (p) (h : p ∈ w) : GuardedWords.Controlled (b := B) (U := U) p := by
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h <;> rw [h] <;> apply entries
  exact Order.bilinear_fixed (Estimates.constant (b := B) (weight j ν σ : ℂ) U) (word_order uo w all (hf ν)) uo
    (ContinuousLinearMap.mul ℝ ℂ)

variable {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b) {f : ι → PhaseSpace → E}
variable (jf : Fixed (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f)

include jf

theorem waves (n : ℕ) (j : Fin 4) : Order (input (ball (0:E) R) G) a.terminal n
    (fun i r => wave (a.object i).solver (f i) (frequency r) n j) := by
  let ev : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have one (k : ℕ) := plane_order a.terminal_open ((GuardedChart.phase_jets a).restrict a.in_target)
    ((GuardedChart.histories a jf k).1.post a.terminal_open ev)
  induction n with
  | zero => exact one 0
  | succ n ih => exact (ih.times_frequency a.terminal_open).add ((one (n+1)).promote (Nat.zero_le (n+1))) a.terminal_open

theorem residuals (n : ℕ) (j : Fin 4) : Order (input (ball (0:E) R) G) a.terminal 2
    (fun i r z => residual (a.object i).solver (history (a.object i).solver (f i) n) (frequency r) z j) := by
  obtain ⟨h,u,v⟩ := GuardedChart.histories a jf n
  let ev : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have t := a.terminal_open
  have A := (((GuardedChart.part a h 2).add (GuardedChart.part a u 1) t).add (GuardedChart.part a v 0) t).post t ev
  have B := ((GuardedChart.part a h 1).add (GuardedChart.part a u 0) t).post t ev
  have C := (GuardedChart.part a h 0).post t ev
  have φ := (GuardedChart.phase_jets a).restrict a.in_target
  have pa := ((plane_order t φ A).times_frequency t).times_frequency t
  have pb := ((plane_order t φ B).times_frequency t).promote (by decide : 1 ≤ 2)
  have pc := (plane_order t φ C).promote (by decide : 0 ≤ 2)
  apply ((pa.add pb t).add pc t).congr_on t
  intro i r _ z _
  simp only [FiniteWaves.residual,packet,Function.comp_apply,ev,ContinuousLinearMap.proj_apply,Pi.add_apply,Complex.ofReal_add]
  ring

theorem profiles {D : Set PhaseSpace} (do' : IsOpen D)
    (line : ∀ i q, q ∈ D → ∀ t ∈ uIcc 0 T, (t,q) ∈ a.terminal i)
    (positions : ∀ q ∈ D, q.1 ∈ ball (0:E) R) (n : ℕ) (j : Fin 4) :
    Order (input (ball (0:E) R) G) (fun _ => D) 0 (fun i => FieldOrder.profile (a.object i).solver (f i) T n j) := by
  let C : Set TimePhase := univ ×ˢ D
  have co : IsOpen C := isOpen_univ.prod do'
  let snd := ContinuousLinearMap.snd ℝ ℝ PhaseSpace
  have av (k : Fin 4) := (waves a jf n k).time_integral a.terminal_open (fun _ => do') line
  have liftedInput (k : Fin 4) : Order (input (ball (0:E) R) G) (fun _ => C) n
      (fun i r => TimeAverage.average T (wave (a.object i).solver (f i) (frequency r) n k)) :=
    (av k).pre_linear (fun _ => do') snd (fun _ _ hz => hz.2)
  have ops := GuardedChart.entries_on a (U := fun _ => C) (fun _ => co) (fun _ _ hz => positions _ hz.2)
  have lift := lifted_order (fun _ => co) ops liftedInput j
  let zero := ContinuousLinearMap.inr ℝ ℝ PhaseSpace
  have cut := lift.pre_linear (U := fun _ => D) (fun _ => co) zero (fun _ _ h => ⟨trivial,h⟩)
  exact Order.divide_frequency 0 (n+3) (by simpa only [Nat.zero_add] using cut) (fun _ => do')

end
end Conformal49.GuardedPackets
