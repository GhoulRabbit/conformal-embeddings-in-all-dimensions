import Conformal49.MovingFamilyJets
import Conformal49.AmplitudeJets

/-! The full differential part of every stage of the transport hierarchy
on the actual coordinate image, including all coordinate derivatives. -/
namespace Conformal49.MovingAmplitudeWords
open Set Matrix OscillatoryWords OscillatoryExpansion GeometricCofactor
open FiniteFamilyBounds MovingFamilyJets Schlafli.FourDimReconstruction HamiltonFamily
open Schlafli.FourSymbolStability (unitVector)
open scoped ContDiff Topology
noncomputable section
variable {ι : Type} {b : Budget ι} {U : ι → Set TimePhase}

structure Controlled (p : ι → Op) : Prop where
  vector : On b U (fun i => (p i).vector)
  scalar : On b U (fun i => (p i).scalar)

private theorem dot (uo : ∀ i, IsOpen (U i)) {a v : ι → TimePhase → E} (A : On b U a) (B : On b U v) :
    On b U (fun i z => a i z ⬝ᵥ v i z) := by
  let ev (k : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj k
  exact On.sum Finset.univ _ uo (fun k _ => (A.post uo (ev k)).mul (B.post uo (ev k)) uo)

private theorem covector_est (uo : ∀ i, IsOpen (U i)) {S : ι → TimePhase → ℝ} (p : On b U S) :
    On b U (fun i => covector (S i)) := by
  let ev (k : Fin 4) := ContinuousLinearMap.apply ℝ ℝ (spatial (unitVector k))
  exact On.tuple _ uo (fun k => (p.deriv uo).post uo (ev k))

private theorem operation (uo : ∀ i, IsOpen (U i)) {p : ι → Op} (hp : Controlled (b := b) (U := U) p)
    {v : ι → TimePhase → ℝ} (hv : On b U v) : On b U (fun i => (p i).apply (v i)) :=
  (hp.scalar.mul hv uo).add ((hv.deriv uo).apply (hp.vector.post uo spatial) uo) uo

private theorem frequency (uo : ∀ i, IsOpen (U i)) {p : ι → Op} (hp : Controlled (b := b) (U := U) p)
    {S : ι → TimePhase → ℝ} (hs : On b U S) : On b U (fun i => (p i).frequency (S i)) :=
  dot uo hp.vector (covector_est uo hs)

theorem coefficients (uo : ∀ i, IsOpen (U i)) (w : List (ι → Op))
    (hw : ∀ p ∈ w, Controlled (b := b) (U := U) p) {S v : ι → TimePhase → ℝ}
    (hs : On b U S) (hv : On b U v) (k : ℕ) :
    On b U (fun i => coeff (w.map fun p => p i) (S i) (v i) k) := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => exact hv
    | succ k => exact On.constant (b := b) (0:ℝ) U
  | cons p w ih =>
    have one := hw p (List.mem_cons_self ..)
    have rest := fun q (hq : q ∈ w) => hw q (List.mem_cons_of_mem _ hq)
    cases k with
    | zero => exact operation uo one (ih rest 0)
    | succ k => exact (operation uo one (ih rest (k+1))).add ((frequency uo one hs).mul (ih rest k) uo) uo

theorem part (uo : ∀ i, IsOpen (U i)) {G : ι → E → W} {S : ι → TimePhase → ℝ}
    (entries : ∀ j k, Controlled (b := b) (U := U) (fun i => OperatorEntries.entry (G i) j k))
    (hs : On b U S) {v : ι → TimePhase → E} (hv : On b U v) (n : ℕ) :
    On b U (fun i => AmplitudeJets.part (G i) (S i) n (v i)) := by
  let ev (ν : Fin 4) : E →L[ℝ] ℝ := ContinuousLinearMap.proj ν
  apply On.tuple _ uo
  intro j
  change On b U (fun i z => ∑ ν : Fin 4, ∑ l : Fin 4, ∑ σ : Perm3,
    weight l ν σ * coeff (term (G i) j l ν σ) (S i) (fun x => v i x ν) n z)
  apply On.sum Finset.univ _ uo
  intro ν _
  apply On.sum Finset.univ _ uo
  intro l _
  apply On.sum Finset.univ _ uo
  intro σ _
  let entry (j k : Fin 4) := fun i => OperatorEntries.entry (G i) j k
  let w := [entry j l,entry (ν.succAbove (σ 0)) (l.succAbove 0),entry (ν.succAbove (σ 1)) (l.succAbove 1),
    entry (ν.succAbove (σ 2)) (l.succAbove 2)]
  have all (p) (hp : p ∈ w) : Controlled (b := b) (U := U) p := by
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h | h | h | h <;> rw [h] <;> apply entries
  exact (On.constant (b := b) (weight l ν σ) U).mul (coefficients uo w all hs (hv.post uo (ev ν)) n) uo

end
end Conformal49.MovingAmplitudeWords
