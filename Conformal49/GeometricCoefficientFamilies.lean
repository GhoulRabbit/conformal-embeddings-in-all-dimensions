import Conformal49.FamilyOperations
import Conformal49.WaveWordJets
import Conformal49.ReferenceJetControl

/-! The actual principal and zeroth-order coefficients of the geometry
have uniform finite jets on a common ball expressed in the derivatives
of the varying immersion. -/
namespace Conformal49.GeometricCoefficientFamilies
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceNeighborhood (Jet jet rowMap pivotMatrix coefficients)
open ReferenceFlow (ThirdJet thirdJet)
open FiniteFamilyBounds PhysicalJetBounds HamiltonFamily WaveWordJets
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
variable {ι : Type}

def low (j : Fin 4) (z : Jet) : E := rowMap z *ᵥ Fin.append (unitVector j) (fun _ : Fin 6 => (0:ℝ))

theorem low_value (G : E → W) (x : E) (j : Fin 4) :
    reducedOperator G (OperatorEntries.basis j) x = low j (jet G x) := by
  have zero : symGradient (OperatorEntries.basis j) x = 0 := by
    ext l k
    have h (s t : Fin 4) : directional (OperatorEntries.basis j s) t x = 0 := by
      change (fderiv ℝ (fun _ : E => unitVector j s) x) (axis t) = 0
      simp
    simp [symGradient,h]
  simp only [reducedOperator,zero,reducedRows,low,ReferenceNeighborhood.rowMap_jet]
  ext i
  simp [OperatorEntries.basis]

theorem low_smooth (j : Fin 4) : ContDiffOn ℝ ord (low j) {z : Jet | (pivotMatrix z).det ≠ 0} := by
  let U := {z : Jet | (pivotMatrix z).det ≠ 0}
  let e := Fin.append (unitVector j) (fun _ : Fin 6 => (0:ℝ))
  apply contDiffOn_pi.mpr
  intro l
  change ContDiffOn ℝ ord (fun z => ∑ k, rowMap z l k * e k) U
  exact ContDiffOn.sum (fun k _ => ((contDiffOn_pi.mp (contDiffOn_pi.mp ReferenceNeighborhood.rowMap_smooth l) k).mul contDiffOn_const))

theorem jet_family {U : Set E} (uo : IsOpen U) (G : ι → E → W)
    (sg : ∀ i, ContDiffOn ℝ ord (G i) U) : Estimates (input U G) U (fun i => jet (G i)) := by
  refine ⟨fun i => ReferenceNeighborhood.jet_smooth uo (sg i),?_⟩
  intro n
  exact ⟨n+2,fun M mn => ⟨M,mn,fun i jg => ReferenceJetControl.second uo (sg i) n mn jg⟩⟩

theorem coefficients_of_embeddings {U : Set E} (uo : IsOpen U) (G : ι → E → W)
    (sg : ∀ i, ContDiffOn ℝ ord (G i) U) (S : Set ThirdJet) (cs : IsCompact S)
    (reg : ∀ j ∈ S, FieldJetBounds.regular j.1) (inside : ∀ i x, x ∈ U → thirdJet (G i) x ∈ S) :
    Estimates (input U G) U (fun i => principalCoefficient (G i)) ∧
      ∀ j, Estimates (input U G) U (fun i => reducedOperator (G i) (OperatorEntries.basis j)) := by
  let J : Set Jet := Prod.fst '' S
  have compact : IsCompact J := cs.image continuous_fst
  let V := {z : Jet | (pivotMatrix z).det ≠ 0}
  have vo : IsOpen V := isOpen_ne.preimage (Continuous.matrix_det ReferenceNeighborhood.pivotMatrix_continuous)
  have sub : J ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact reg p hp
  have map (i) : MapsTo (jet (G i)) U J := fun x hx => ⟨thirdJet (G i) x,inside i x hx,rfl⟩
  have jf := jet_family uo G sg
  constructor
  · exact (jf.compact_model uo vo coefficients ReferenceNeighborhood.coefficients_smooth_on_regular J compact sub map).congr_on uo
      (fun i x _ => (ReferenceNeighborhood.coefficients_jet (G i) x).symm)
  · intro j
    exact (jf.compact_model uo vo (low j) (low_smooth j) J compact sub map).congr_on uo
      (fun i x _ => low_value (G i) x j)

private theorem observe {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {budget : Budget ι} {f : ι → E → Y}
    {U : Set E} {V : Set TimePhase} (uo : IsOpen U) (vo : IsOpen V)
    (pos : ∀ z ∈ V, z.2.1 ∈ U) (L : Y →L[ℝ] Z) (a : Estimates budget U f) :
    Estimates budget V (fun i (z : TimePhase) => L (f i z.2.1)) := by
  let π : TimePhase →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))
  have cap := Estimates.pre_linear (b := budget) (U := V) (V := U) (f := f) a uo π (fun z hz => pos z hz)
  exact Estimates.post (f := fun i => f i ∘ π) cap vo L

attribute [local irreducible] principalCoefficient reducedOperator

theorem entries {U : Set E} (uo : IsOpen U) (G : ι → E → W)
    (sg : ∀ i, ContDiffOn ℝ ord (G i) U) (S : Set ThirdJet) (cs : IsCompact S)
    (reg : ∀ j ∈ S, FieldJetBounds.regular j.1) (inside : ∀ i x, x ∈ U → thirdJet (G i) x ∈ S)
    (V : Set TimePhase) (vo : IsOpen V) (pos : ∀ z ∈ V, z.2.1 ∈ U) (j k : Fin 4) :
    WaveWordJets.Controlled (b := input U G) (U := V) (fun i => OperatorEntries.entry (G i) j k) := by
  obtain ⟨a,r⟩ := coefficients_of_embeddings uo G sg S cs reg inside
  let component : Coeff →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => E) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => (Fin 4 → E)) j)
  let val : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact ⟨observe uo vo pos component a,observe uo vo pos val (r k)⟩

end
end Conformal49.GeometricCoefficientFamilies
