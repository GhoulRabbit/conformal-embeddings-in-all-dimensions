import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace Schlafli.Rescaling

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pull back the domain by inverse dilation, and dilate the immersion in its target. -/
noncomputable def dilatedMap (r : ℝ) (F : E → V) (y : E) : V := r • F (r⁻¹ • y)

def dilatedDomain (r : ℝ) (U : Set E) : Set E := {y | r⁻¹ • y ∈ U}

theorem dilatedDomain_open {U : Set E} (hU : IsOpen U) (r : ℝ) :
    IsOpen (dilatedDomain r U) := hU.preimage (continuous_id.const_smul (r⁻¹))

theorem fderiv_dilatedMap {r : ℝ} (hr : r ≠ 0) {F : E → V} {y : E}
    (hF : DifferentiableAt ℝ F (r⁻¹ • y)) :
    fderiv ℝ (dilatedMap r F) y = fderiv ℝ F (r⁻¹ • y) := by
  have hI := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul r⁻¹
  have h := ((hF.hasFDerivAt.comp y hI).const_smul r).fderiv
  change fderiv ℝ (dilatedMap r F) y = _ at h
  rw [h]
  ext v
  simp [smul_smul, hr]

/-- A scalar factor pulled back by the dilation has one factor of `r⁻¹` in its derivative. -/
theorem fderiv_factor {r : ℝ} {a : E → ℝ} {y : E}
    (ha : DifferentiableAt ℝ a (r⁻¹ • y)) :
    fderiv ℝ (fun z => a (r⁻¹ • z)) y = r⁻¹ • fderiv ℝ a (r⁻¹ • y) := by
  have hI := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul r⁻¹
  have h := (ha.hasFDerivAt.comp y hI).fderiv
  change fderiv ℝ (fun z => a (r⁻¹ • z)) y = _ at h
  rw [h]
  ext v
  simp

theorem contDiffOn_factor {n} {a : E → V} {U : Set E} (ha : ContDiffOn ℝ n a U) (r : ℝ) :
    ContDiffOn ℝ n (fun z => a (r⁻¹ • z)) (dilatedDomain r U) := by
  have hI : ContDiff ℝ n (fun z : E => r⁻¹ • z) := contDiff_id.const_smul r⁻¹
  exact ha.comp hI.contDiffOn (fun _ hx => hx)

theorem contDiffOn_dilatedMap {n} {F : E → V} {U : Set E} (hF : ContDiffOn ℝ n F U) (r : ℝ) :
    ContDiffOn ℝ n (dilatedMap r F) (dilatedDomain r U) :=
  (contDiffOn_factor hF r).const_smul r

theorem isEmbedding_dilatedMap {r : ℝ} (hr : r ≠ 0) {F : E → V} {U : Set E}
    (hF : Topology.IsEmbedding (fun x : U => F x.1)) :
    Topology.IsEmbedding (fun y : dilatedDomain r U => dilatedMap r F y.1) := by
  have hdom : Topology.IsEmbedding (fun x : E => r⁻¹ • x) :=
    (Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr)).isEmbedding
  have htar : Topology.IsEmbedding (fun x : V => r • x) :=
    (Homeomorph.smulOfNeZero r hr).isEmbedding
  have hm : Set.MapsTo (fun x : E => r⁻¹ • x) (dilatedDomain r U) U := fun _ hx => hx
  exact htar.comp (hF.comp (hdom.restrict hm))

/-- Pull a local solution for `g(r • x)` back to a solution for `g(y)`. -/
theorem conformal_equation {r : ℝ} (hr : r ≠ 0)
    (F : (Fin 4 → ℝ) → (Fin 9 → ℝ)) (a : (Fin 4 → ℝ) → ℝ)
    (g : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ))
    (hF : ∀ x ∈ U, DifferentiableAt ℝ F x)
    (heq : ∀ x ∈ U, ∀ v w : Fin 4 → ℝ,
      (∑ i : Fin 9, fderiv ℝ F x v i * fderiv ℝ F x w i) = a x * g (r • x) v w)
    (y : Fin 4 → ℝ) (hy : y ∈ dilatedDomain r U) (v w : Fin 4 → ℝ) :
    (∑ i : Fin 9, fderiv ℝ (dilatedMap r F) y v i * fderiv ℝ (dilatedMap r F) y w i) =
        a (r⁻¹ • y) * g y v w := by
  rw [fderiv_dilatedMap hr (hF _ hy)]
  simpa [smul_smul, hr] using heq (r⁻¹ • y) hy v w

#print axioms fderiv_dilatedMap
#print axioms fderiv_factor
#print axioms contDiffOn_dilatedMap
#print axioms isEmbedding_dilatedMap
#print axioms conformal_equation
end Schlafli.Rescaling
