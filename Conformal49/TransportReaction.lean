import Conformal49.ScalarizedEvolution

/-! The geometric zeroth-order transport matrix as a smooth field of endomorphisms. -/
namespace Conformal49.TransportReaction
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi OscillatoryWords OscillatoryExpansion GeometricCofactor
open scoped Topology ContDiff
noncomputable section
abbrev M := Fin 4 → Fin 4 → ℝ

private def matrixLinear : M →ₗ[ℝ] (E →L[ℝ] E) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  map_add' A B := by ext v i; exact congrFun (Matrix.add_mulVec A B v) i
  map_smul' a A := by ext v i; exact congrFun (Matrix.smul_mulVec_assoc a A v) i

def reaction (G : E → W) (S : TimePhase → ℝ) (z : TimePhase) : E →L[ℝ] E :=
  -matrixLinear (fun i ν => damping G S z i ν)

theorem reaction_apply (G : E → W) (S : TimePhase → ℝ) (z : TimePhase) (v : E) (i : Fin 4) :
    reaction G S z v i = -∑ ν, damping G S z i ν * v ν := rfl

theorem smooth {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U) :
    ContDiffOn ℝ ord (reaction G S) U := by
  let B (z : TimePhase) : M := fun i ν => damping G S z i ν
  have entry (i ν : Fin 4) : ContDiffOn ℝ ord (fun z => B z i ν) U := by
    change ContDiffOn ℝ ord (fun z => ∑ j, ∑ σ, weight j ν σ * transport (term G i j ν σ) S (fun _ => 1) z) U
    apply ContDiffOn.sum; intro j _
    apply ContDiffOn.sum; intro σ _
    have c := smooth_coeff uo _ (term_smooth op hg piv inside i j ν σ) hs
      (contDiffOn_const (c := (1:ℝ))) 3
    have same := subleading (OperatorEntries.entry G i j) (minor G j ν σ) S (fun _ => 1)
    change coeff (term G i j ν σ) S (fun _ => 1) 3 = _ at same
    rw [same] at c
    exact contDiffOn_const.mul c
  have sm : ContDiffOn ℝ ord B U := contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (entry i)
  exact (matrixLinear.toContinuousLinearMap.contDiff.comp_contDiffOn sm).neg

theorem components {G : E → W} {S : TimePhase → ℝ} {u : TimePhase → E} {f : TimePhase → E} {z : TimePhase}
    (smooth : DifferentiableAt ℝ u z)
    (evolves : fderiv ℝ u z (PhaseAdvection.drift G S z) = reaction G S z (u z) + f z) (i : Fin 4) :
    ScalarizedEvolution.transportSystem G S (fun j q => u q j) i z = f z i := by
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have d := congrArg (fun L : TimePhase →L[ℝ] ℝ => L (PhaseAdvection.drift G S z))
    (π.hasFDerivAt.comp z smooth.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => u q i) z (PhaseAdvection.drift G S z) = fderiv ℝ u z (PhaseAdvection.drift G S z) i at d
  simp only [ScalarizedEvolution.transportSystem,d,evolves,Pi.add_apply,reaction_apply]
  abel

end
end Conformal49.TransportReaction
