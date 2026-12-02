import Schlafli.MovingMetricIdentity

namespace Schlafli.MovingSeedJet
open Matrix ThreeMovingPencil ThreeParameterMap MovingMetricIdentity ParameterVariation
open ThreePolynomialSeed ThreeReferenceData
noncomputable section

/-- Derivative in a coordinate direction of the two reference quadratics. -/
def gradient (j : I) : T →L[ℝ] N := ContinuousLinearMap.pi fun k =>
  ∑ i : I,(seedForm k j i : ℝ) • (ContinuousLinearMap.proj (R:=ℝ) i : T →L[ℝ] ℝ)

theorem seed_gradient (j : I) : d seedNormal j = gradient j := by
  funext x k
  unfold d
  rw [(seed_fderiv x _).2]
  change cross (seedForm k) x (basis j)/2 = ∑ i : I,(seedForm k j i : ℝ) * x i
  fin_cases j <;> fin_cases k <;> norm_num [basis,Matrix.one_apply,seedForm,first,second,
    symmetric,cross,ThreePolynomialSeed.dot,act,Fin.sum_univ_three] <;>
    norm_num [Fin.ext_iff] <;> ring

theorem seed_hessian (i j : I) (x : T) (k : Fin 2) :
    d (d seedNormal j) i x k = seedForm k i j := by
  rw [seed_gradient j]
  unfold d
  rw [(gradient j).fderiv]
  have hs : ∀ (a : Fin 2) (b c : I), seedForm a b c = seedForm a c b := by decide
  simp [gradient,basis,Matrix.one_apply,hs k j i] 

/-- Exact jet agreement along the entire physical reference map, including
the ignored padding slot in the rectangular jet encoding. -/
theorem seed_matches (x : T) : ∃ d₁ t, actualJet 0 cubic seedNormal x = seed d₁ t := by
  refine ⟨(actualJet 0 cubic seedNormal x).2.1,(fun i j => d (d cubic j) i x),?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext a i j k
  fin_cases a
  · rfl
  · fin_cases k <;> first | exact seed_hessian i j x 0 | exact seed_hessian i j x 1

theorem seed_good (x : T) : Good (actualJet 0 cubic seedNormal x) := by
  obtain ⟨d₁,t,h⟩ := seed_matches x
  rw [h]
  exact (chart d₁ t).self_of_nhds

#print axioms seed_matches
#print axioms seed_good
end
end Schlafli.MovingSeedJet


