import Conformal49.OscillatoryWords
import Conformal49.RayAmplitude

/-! Scalar first-order entries of the actual reduced geometric operator. -/
namespace Conformal49.OperatorEntries
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open CharacteristicTransport OscillatoryWords HamiltonFamily
open scoped Topology ContDiff
noncomputable section

def basis (j : Fin 4) (k : Fin 4) (_ : E) : ℝ := unitVector j k

def entry (G : E → W) (i j : Fin 4) : Op where
  vector z := principalCoefficient G z.2.1 i j
  scalar z := reducedOperator G (basis j) z.2.1 i

private theorem pull_position {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Set E} {U : Set TimePhase} (inside : ∀ z ∈ U, z.2.1 ∈ Ω) (f : E → Z)
    (h : ContDiffOn ℝ ord f Ω) : ContDiffOn ℝ ord (fun z : TimePhase => f z.2.1) U := by
  let pr := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ ReferenceRays.PhaseSpace)
  have sub : MapsTo pr U Ω := fun {z} hz => inside z hz
  exact h.comp (pr.contDiff.contDiffOn) sub

theorem entry_smooth {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {U : Set TimePhase} (inside : ∀ z ∈ U, z.2.1 ∈ Ω) (i j : Fin 4) : (entry G i j).SmoothOn U := by
  have all : ContDiffOn ℝ ord (principalCoefficient G) Ω := moving_coefficients_smooth op hg piv
  have row : ContDiffOn ℝ ord (fun x => principalCoefficient G x i) Ω := contDiffOn_pi.mp all i
  have vec : ContDiffOn ℝ ord (fun x => principalCoefficient G x i j) Ω := contDiffOn_pi.mp row j
  have b := WaveOnPatch.operator_smooth op hg piv (V := basis j) (fun _ => contDiffOn_const)
  have lower : ContDiffOn ℝ ord (fun x => reducedOperator G (basis j) x i) Ω :=
    contDiffOn_pi.mp b i
  exact ⟨pull_position inside _ vec, pull_position inside _ lower⟩

theorem symbol_entry (G : E → W) (i j : Fin 4) (z : TimePhase) (ξ : X) :
    (entry G i j).symbol z ξ = pencil (principalCoefficient G z.2.1) ξ i j := rfl

private theorem op_zero (G : E → W) (x : E) : reducedOperator G (fun _ _ => 0) x = 0 := by
  have zo : symGradient (fun _ _ => 0) x = 0 := by ext; simp [symGradient,directional]
  simp only [reducedOperator,zo,reducedRows]
  have rhs : Fin.append (fun _ : Fin 4 => (0:ℝ)) (fun _ : Fin 6 => (0:ℝ)) = 0 := by
    funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  change (remaining G x * (pivot G x)⁻¹) *ᵥ Fin.append (fun _ : Fin 4 => (0:ℝ)) (fun _ : Fin 6 => (0:ℝ)) - 0 = 0
  rw [rhs]; simp

theorem op_sum (G : E → W) (U : Fin 4 → Field) {x : E}
    (sm : ∀ i j, DifferentiableAt ℝ (U i j) x) (s : Finset (Fin 4)) :
    reducedOperator G (fun j y => ∑ i ∈ s, U i j y) x = ∑ i ∈ s, reducedOperator G (U i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using op_zero G x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [operator_add,ih]
    · exact sm i
    · exact fun j => DifferentiableAt.sum (fun k _ => sm k j)

theorem spatial_form (G : E → W) (X : Field) {x : E} (sm : ∀ j, DifferentiableAt ℝ (X j) x) (i : Fin 4) :
    reducedOperator G X x i = ∑ j, (reducedOperator G (basis j) x i * X j x +
      fderiv ℝ (X j) x (principalCoefficient G x i j)) := by
  classical
  let U : Fin 4 → Field := fun j k y => X j y * basis j k y
  have eqn : (fun k y => ∑ j, U j k y) = X := by
    funext k y; simp [U,basis,unitVector]
  have sum := op_sum G U (x := x) (fun j k => (sm j).mul_const _) Finset.univ
  rw [eqn] at sum
  change reducedOperator G X x i = _
  rw [sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have one := reducedOperator_mul G (basis j) (X j) x (fun _ => differentiableAt_const _) (sm j)
  change reducedOperator G (U j) x = _ at one
  rw [one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm (X j x)]
  congr 1
  rw [← moving_pencil_action]
  have matrixUnit (A : Matrix (Fin 4) (Fin 4) ℝ) : (A *ᵥ unitVector j) i = A i j := by
    simp [Matrix.mulVec,dotProduct,unitVector]
  change (pencil (principalCoefficient G x) (differential (X j) x) *ᵥ unitVector j) i = _
  rw [matrixUnit,RayAmplitude.along_direction]
  rfl

def slice (z : TimePhase) (x : E) : TimePhase := (z.1,(x,z.2.2))

theorem actual (G : E → W) (u : Fin 4 → TimePhase → ℝ) (z : TimePhase)
    (sm : ∀ j, DifferentiableAt ℝ (u j) z) (i : Fin 4) :
    reducedOperator G (fun j => u j ∘ slice z) z.2.1 i = ∑ j, (entry G i j).apply (u j) z := by
  have pair : HasFDerivAt (fun x : E => (x,z.2.2)) ((ContinuousLinearMap.id ℝ E).prod 0) z.2.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const z.2.2 z.2.1)
  have line : HasFDerivAt (slice z) ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod 0)) z.2.1 :=
    (hasFDerivAt_const z.1 z.2.1).prodMk pair
  have inj : HasFDerivAt (slice z) spatial z.2.1 := line.congr_fderiv (by ext v <;> rfl)
  have der (j : Fin 4) : HasFDerivAt (u j ∘ slice z) ((fderiv ℝ (u j) z).comp spatial) z.2.1 :=
    (sm j).hasFDerivAt.comp z.2.1 inj
  rw [spatial_form G _ (fun j => (der j).differentiableAt)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(der j).fderiv]
  rfl

end
end Conformal49.OperatorEntries
