import Conformal49.MovingAmplitudeWords
import Conformal49.TransportReaction

/-! Every coefficient in a finite oscillatory differential word has
uniform finite-jet bounds when its scalar and vector coefficients and
phase do. This includes the actual four-by-four transport reaction. -/
namespace Conformal49.WaveWordJets
open Set Filter Matrix FiniteFamilyBounds OscillatoryWords OscillatoryExpansion GeometricCofactor
open Schlafli.FourDimReconstruction HamiltonFamily
open Schlafli.FourSymbolStability (unitVector)
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {ι : Type} {b : Budget ι} {U : Set TimePhase}

structure Controlled (p : ι → Op) : Prop where
  vector : Estimates b U (fun i => (p i).vector)
  scalar : Estimates b U (fun i => (p i).scalar)

theorem coefficients (uo : IsOpen U) (w : List (ι → Op))
    (hw : ∀ p ∈ w, Controlled (b := b) (U := U) p) {S v : ι → TimePhase → ℝ}
    (hs : Estimates b U S) (hv : Estimates b U v) (k : ℕ) :
    Estimates b U (fun i => coeff (w.map fun p => p i) (S i) (v i) k) := by
  exact (MovingAmplitudeWords.coefficients (U := fun _ => U) (fun _ => uo) w (fun p h =>
    ⟨MovingFamilyJets.On.of_fixed (hw p h).vector,MovingFamilyJets.On.of_fixed (hw p h).scalar⟩)
    (MovingFamilyJets.On.of_fixed hs) (MovingFamilyJets.On.of_fixed hv) k).fixed

theorem damping (uo : IsOpen U) {G : ι → E → W} {S : ι → TimePhase → ℝ}
    (entries : ∀ j k, Controlled (b := b) (U := U) (fun i => OperatorEntries.entry (G i) j k))
    (hs : Estimates b U S) (j ν : Fin 4) :
    Estimates b U (fun i z => GeometricCofactor.damping (G i) (S i) z j ν) := by
  apply Estimates.sum Finset.univ _ uo
  intro l _
  apply Estimates.sum Finset.univ _ uo
  intro σ _
  let entry (j k : Fin 4) := fun i => OperatorEntries.entry (G i) j k
  let w := [entry j l,entry (ν.succAbove (σ 0)) (l.succAbove 0),entry (ν.succAbove (σ 1)) (l.succAbove 1),
    entry (ν.succAbove (σ 2)) (l.succAbove 2)]
  have all (p) (hp : p ∈ w) : Controlled (b := b) (U := U) p := by
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h | h | h | h <;> rw [h] <;> apply entries
  have c := coefficients uo w all hs (Estimates.constant (b := b) (1:ℝ) U) 3
  have t : Estimates b U (fun i => transport (term (G i) j l ν σ) (S i) (fun _ => 1)) := by
    apply c.congr_on uo
    intro i x _
    exact congrFun (subleading (OperatorEntries.entry (G i) j l) (minor (G i) l ν σ) (S i) (fun _ => 1)).symm x
  exact (Estimates.constant (b := b) (weight l ν σ) U).mul t uo

private def mat : TransportReaction.M →ₗ[ℝ] (E →L[ℝ] E) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  map_add' A B := by ext v i; exact congrFun (Matrix.add_mulVec A B v) i
  map_smul' a A := by ext v i; exact congrFun (Matrix.smul_mulVec_assoc a A v) i

theorem reaction (uo : IsOpen U) {G : ι → E → W} {S : ι → TimePhase → ℝ}
    (entries : ∀ j k, Controlled (b := b) (U := U) (fun i => OperatorEntries.entry (G i) j k))
    (hs : Estimates b U S) : Estimates b U (fun i => TransportReaction.reaction (G i) (S i)) := by
  have rows (j : Fin 4) := Estimates.tuple _ uo (fun k => damping uo entries hs j k)
  have matrix := Estimates.tuple _ uo rows
  exact matrix.post uo (-mat.toContinuousLinearMap)

end
end Conformal49.WaveWordJets
