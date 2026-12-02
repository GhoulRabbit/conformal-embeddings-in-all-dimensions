import Schlafli.ThreeParameterMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Uniform

namespace Schlafli.ThreeParameterEmbedding
open ThreePolynomialSeed ThreeParameterMap
open scoped NNReal

private def firstThree (y : Target) : Vec := fun i => y (Fin.castLE (by decide) i)

private theorem firstThree_map (s : ℝ) (U : Vec → Vec) (V : Vec → Normal) (x : Vec) :
    firstThree (map5 s U V x) = x + s • U x := by
  funext i
  fin_cases i <;> rfl

/-- The complete five-coordinate map is an embedding on any subset on which
its horizontal perturbation has Lipschitz constant strictly less than one.
The normal component only needs continuity on this subset. -/
theorem map5_isEmbedding {D : Set Vec} {s : ℝ} {U : Vec → Vec} {V : Vec → Normal}
    {K : ℝ≥0} (hK : K < 1) (hu : LipschitzOnWith K (fun x => s • U x) D)
    (hv : ContinuousOn V D) : Topology.IsEmbedding (fun x : D => map5 s U V x) := by
  have hu' : LipschitzWith K (fun x : D => s • U x) := hu.to_restrict
  have horiz : UniformContinuous (fun x : D => (x : Vec) + s • U x) :=
    isometry_subtype_coe.uniformContinuous.add hu'.uniformContinuous
  have lower := (AntilipschitzWith.subtype_coe D).add_lipschitzWith hu' (by simpa using hK)
  have emb : Topology.IsEmbedding (fun x : D => (x : Vec) + s • U x) :=
    (lower.isUniformEmbedding horiz).isEmbedding
  have vert : Continuous (fun x : D => Real.sqrt s • V x) :=
    (continuousOn_iff_continuous_restrict.mp hv).const_smul _
  have cf : Continuous (fun x : D => map5 s U V x) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply (0 : Fin 3)).comp horiz.continuous
    · exact (continuous_apply (1 : Fin 3)).comp horiz.continuous
    · exact (continuous_apply (2 : Fin 3)).comp horiz.continuous
    · exact (continuous_apply (0 : Fin 2)).comp vert
    · exact (continuous_apply (1 : Fin 2)).comp vert
  have cp : Continuous firstThree := continuous_pi fun i => continuous_apply _
  apply Topology.IsEmbedding.of_comp cf cp
  have fac : (firstThree ∘ (fun x : D => map5 s U V x)) = fun x : D => (x : Vec) + s • U x :=
    funext fun x => firstThree_map s U V x
  rw [fac]
  exact emb

/-- The same conclusion from a uniform bound on the actual derivative of
the horizontal perturbation on a convex coordinate domain. -/
theorem map5_isEmbedding_of_derivative {D : Set Vec} {s : ℝ} {U : Vec → Vec}
    {V : Vec → Normal} {K : ℝ≥0} (hD : Convex ℝ D) (hK : K < 1)
    (hu : ∀ x ∈ D, DifferentiableAt ℝ (fun y => s • U y) x)
    (hbound : ∀ x ∈ D, ‖fderiv ℝ (fun y => s • U y) x‖₊ ≤ K)
    (hv : ContinuousOn V D) : Topology.IsEmbedding (fun x : D => map5 s U V x) :=
  map5_isEmbedding hK (hD.lipschitzOnWith_of_nnnorm_fderiv_le hu hbound) hv

#print axioms map5_isEmbedding
#print axioms map5_isEmbedding_of_derivative
end Schlafli.ThreeParameterEmbedding
