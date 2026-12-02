import Conformal49.FieldJetBounds
import Conformal49.FiniteJetTuples

/-! The two- and three-jet maps used by the Hamiltonian are controlled
by the original embedding on the same physical set, with exactly the
indicated number of derivatives and sup-norm constant one. -/
namespace Conformal49.ReferenceJetControl
open Set Filter Schlafli.FourDimReconstruction ReferenceNeighborhood ReferenceFlow PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000

private theorem directional_control {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} (uo : IsOpen U) {F : E → V} (sf : ContDiffOn ℝ ∞ F U) (i : Fin 4) (n : ℕ)
    {M : ℝ} (mn : 0 ≤ M) (jf : JetsOn U F (n+1) M) :
    ContDiffOn ℝ ∞ (directional F i) U ∧ JetsOn U (directional F i) n M := by
  let ev := ContinuousLinearMap.apply ℝ V (axis i)
  have df := sf.fderiv_of_isOpen uo (m := (∞ : WithTop ℕ∞)) (by simp)
  have evn : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one (by
    intro D; simpa [ev,axis,Pi.norm_single] using D.le_opNorm (axis i))
  have bound := FiniteJetCalculus.linear_left uo df ev n (FiniteJetTuples.derivative n jf)
  refine ⟨ev.contDiff.comp_contDiffOn df,fun k hk x hx => (bound k hk x hx).trans ?_⟩
  exact mul_le_of_le_one_left mn evn

theorem second {U : Set E} (uo : IsOpen U) {F : E → W} (sf : ContDiffOn ℝ ∞ F U)
    (n : ℕ) {M : ℝ} (mn : 0 ≤ M) (jf : JetsOn U F (n+2) M) :
    JetsOn U (jet F) n M := by
  have one (i : Fin 4) := directional_control uo sf i (n+1) mn jf
  have two (i j : Fin 4) := directional_control uo (one i).1 j n mn (one i).2
  let a (x : E) (i : Fin 4) := directional F i x
  let b (x : E) (i j : Fin 4) := directional (directional F i) j x
  have sa : ContDiffOn ℝ ∞ a U := contDiffOn_pi.mpr (fun i => (one i).1)
  have sb (i : Fin 4) : ContDiffOn ℝ ∞ (fun x j => b x i j) U := contDiffOn_pi.mpr (fun j => (two i j).1)
  have ja := FiniteJetTuples.tuple uo (fun i => directional F i) (fun i => (one i).1) n mn
    (fun i => lower_order (one i).2 (Nat.le_succ n))
  have jb := FiniteJetTuples.tuple uo (fun i x j => b x i j) sb n mn (fun i =>
    FiniteJetTuples.tuple uo (fun j x => b x i j) (fun j => (two i j).1) n mn (fun j => (two i j).2))
  have bo := FiniteJetTuples.pair uo sa (contDiffOn_pi.mpr sb) n mn ja jb
  simpa only [max_self] using bo

theorem third {U : Set E} (uo : IsOpen U) {F : E → W} (sf : ContDiffOn ℝ ∞ F U)
    (n : ℕ) {M : ℝ} (mn : 0 ≤ M) (jf : JetsOn U F (n+3) M) :
    JetsOn U (thirdJet F) n M := by
  have raw := second uo sf (n+1) mn jf
  have s := jet_smooth uo sf
  have bd := FiniteJetTuples.pair uo s (s.fderiv_of_isOpen uo (m := (∞ : WithTop ℕ∞)) (by simp))
    n mn (lower_order raw (Nat.le_succ n)) (FiniteJetTuples.derivative n raw)
  simpa only [max_self] using bd

end
end Conformal49.ReferenceJetControl
