import Conformal49.GuardedOperations
import Conformal49.AmplitudeJets
import Conformal49.TransportReaction

/-! Finite derivative loss for the actual cofactor words and transport equation. -/
namespace Conformal49.GuardedWords
open Set Matrix OscillatoryWords OscillatoryExpansion GeometricCofactor
open GuardedFamilies Schlafli.FourDimReconstruction HamiltonFamily
open Schlafli.FourSymbolStability (unitVector)
open scoped ContDiff Topology
noncomputable section
variable {ι : Type} {b : Budget ι} {U : ι → Set TimePhase}

structure Controlled (p : ι → Op) : Prop where
  vector : Estimates b U (fun i => (p i).vector)
  scalar : Estimates b U (fun i => (p i).scalar)

private theorem dot (uo : ∀ i, IsOpen (U i)) {a v : ι → TimePhase → E} (A : Estimates b U a) (B : Estimates b U v) :
    Estimates b U (fun i z => a i z ⬝ᵥ v i z) := by
  let ev (k : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj k
  exact Estimates.sum Finset.univ _ uo (fun k _ => (A.post uo (ev k)).mul (B.post uo (ev k)) uo)

private theorem covector_est (uo : ∀ i, IsOpen (U i)) {S : ι → TimePhase → ℝ} (p : Estimates b U S) :
    Estimates b U (fun i => covector (S i)) := by
  let ev (k : Fin 4) := ContinuousLinearMap.apply ℝ ℝ (spatial (unitVector k))
  exact Estimates.tuple _ uo (fun k => (p.deriv uo).post uo (ev k))

private theorem operation (uo : ∀ i, IsOpen (U i)) {p : ι → Op} (hp : Controlled (b := b) (U := U) p)
    {v : ι → TimePhase → ℝ} (hv : Estimates b U v) : Estimates b U (fun i => (p i).apply (v i)) :=
  (hp.scalar.mul hv uo).add ((hv.deriv uo).apply (hp.vector.post uo spatial) uo) uo

private theorem frequency (uo : ∀ i, IsOpen (U i)) {p : ι → Op} (hp : Controlled (b := b) (U := U) p)
    {S : ι → TimePhase → ℝ} (hs : Estimates b U S) : Estimates b U (fun i => (p i).frequency (S i)) :=
  dot uo hp.vector (covector_est uo hs)

theorem coefficients (uo : ∀ i, IsOpen (U i)) (w : List (ι → Op))
    (hw : ∀ p ∈ w, Controlled (b := b) (U := U) p) {S v : ι → TimePhase → ℝ}
    (hs : Estimates b U S) (hv : Estimates b U v) (k : ℕ) :
    Estimates b U (fun i => coeff (w.map fun p => p i) (S i) (v i) k) := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => exact hv
    | succ k => exact Estimates.constant (b := b) (0:ℝ) U
  | cons p w ih =>
    have one := hw p (List.mem_cons_self ..)
    have rest := fun q (hq : q ∈ w) => hw q (List.mem_cons_of_mem _ hq)
    cases k with
    | zero => exact operation uo one (ih rest 0)
    | succ k => exact (operation uo one (ih rest (k+1))).add ((frequency uo one hs).mul (ih rest k) uo) uo

theorem part (uo : ∀ i, IsOpen (U i)) {G : ι → E → W} {S : ι → TimePhase → ℝ}
    (entries : ∀ j k, Controlled (b := b) (U := U) (fun i => OperatorEntries.entry (G i) j k))
    (hs : Estimates b U S) {v : ι → TimePhase → E} (hv : Estimates b U v) (n : ℕ) :
    Estimates b U (fun i => AmplitudeJets.part (G i) (S i) n (v i)) := by
  let ev (ν : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj ν
  apply Estimates.tuple _ uo
  intro j
  change Estimates b U (fun i z => ∑ ν : Fin 4, ∑ l : Fin 4, ∑ σ : Perm3,
    weight l ν σ * coeff (term (G i) j l ν σ) (S i) (fun x => v i x ν) n z)
  apply Estimates.sum Finset.univ _ uo
  intro ν _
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
  exact (Estimates.constant (b := b) (weight l ν σ) U).mul (coefficients uo w all hs (hv.post uo (ev ν)) n) uo


theorem damping (uo : ∀ i, IsOpen (U i)) {G : ι → E → W} {S : ι → TimePhase → ℝ}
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

theorem reaction (uo : ∀ i, IsOpen (U i)) {G : ι → E → W} {S : ι → TimePhase → ℝ}
    (entries : ∀ j k, Controlled (b := b) (U := U) (fun i => OperatorEntries.entry (G i) j k))
    (hs : Estimates b U S) : Estimates b U (fun i => TransportReaction.reaction (G i) (S i)) := by
  have rows (j : Fin 4) := Estimates.tuple _ uo (fun k => damping uo entries hs j k)
  have matrix := Estimates.tuple _ uo rows
  exact matrix.post uo (-mat.toContinuousLinearMap)

end
end Conformal49.GuardedWords
