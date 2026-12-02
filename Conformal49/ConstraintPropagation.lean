import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Propagation of the four metric constraints on a local space-time cylinder.
Here `normal`, `mixed`, `aux` and `tangent` denote E_tt, E_ta, A_ab and E_ab.
Time equations use actual derivatives; spatial derivatives are computed in the
ambient open coordinate chart. No boundary conditions on the sides are used. -/
namespace Conformal49.ConstraintPropagation

open Set Filter
open scoped Topology
noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Field := Space → ℝ → ℝ

def spatialDeriv (a : Fin 3) (f : Field) : Field := fun x t =>
  fderiv ℝ (fun y => f y t) x (Pi.single a 1)

private theorem partial_zero {S : Set Space} (hS : IsOpen S) (f : Field) (t : ℝ)
    (hf : ∀ x ∈ S, f x t = 0) (a : Fin 3) (x : Space) (hx : x ∈ S) :
    spatialDeriv a f x t = 0 := by
  have he : (fun y => f y t) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    Filter.mem_of_superset (hS.mem_nhds hx) hf
  simp [spatialDeriv, he.fderiv_eq]

theorem time_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : Set ℝ} (ho : IsOpen T) (hc : IsPreconnected T)
    (h₀ : (0 : ℝ) ∈ T) (f : ℝ → W) (hf : ∀ t ∈ T, HasDerivAt f 0 t)
    (init : f 0 = 0) (t : ℝ) (ht : t ∈ T) : f t = 0 := by
  have hd : DifferentiableOn ℝ f T := fun t ht =>
    (hf t ht).differentiableAt.differentiableWithinAt
  have hz : T.EqOn (deriv f) 0 := fun t ht => (hf t ht).deriv
  exact (ho.is_const_of_deriv_eq_zero hc hd hz ht h₀).trans init

/-- Zero Cauchy data and the triangular evolution identities propagate all
ten metric entries and the auxiliary second-order constraints on the cylinder. -/
theorem propagate {S : Set Space} {T : Set ℝ} (hS : IsOpen S)
    (hT : IsOpen T) (connected : IsPreconnected T) (timeOrigin : 0 ∈ T)
    (normal : Field) (mixed : Fin 3 → Field) (aux tangent : Fin 3 → Fin 3 → Field)
    (initNormal : ∀ x ∈ S, normal x 0 = 0)
    (initMixed : ∀ a x, x ∈ S → mixed a x 0 = 0)
    (initAux : ∀ a b x, x ∈ S → aux a b x 0 = 0)
    (initTangent : ∀ a b x, x ∈ S → tangent a b x 0 = 0)
    (dNormal : ∀ x ∈ S, ∀ t ∈ T, HasDerivAt (normal x) 0 t)
    (dMixed : ∀ a x, x ∈ S → ∀ t ∈ T,
      HasDerivAt (mixed a x) (spatialDeriv a normal x t / 2) t)
    (dAux : ∀ a b x, x ∈ S → ∀ t ∈ T,
      HasDerivAt (aux a b x) (spatialDeriv a (spatialDeriv b normal) x t / 2) t)
    (dTangent : ∀ a b x, x ∈ S → ∀ t ∈ T, HasDerivAt (tangent a b x)
      (spatialDeriv a (mixed b) x t + spatialDeriv b (mixed a) x t - 2 * aux a b x t) t) :
    ∀ x ∈ S, ∀ t ∈ T, normal x t = 0 ∧ (∀ a, mixed a x t = 0) ∧
      (∀ a b, aux a b x t = 0) ∧ (∀ a b, tangent a b x t = 0) := by
  have hn (t) (ht : t ∈ T) (x) (hx : x ∈ S) : normal x t = 0 :=
    time_zero hT connected timeOrigin _ (dNormal x hx) (initNormal x hx) t ht
  have hpn (t) (ht : t ∈ T) (a) (x) (hx : x ∈ S) : spatialDeriv a normal x t = 0 :=
    partial_zero hS _ _ (hn t ht) a x hx
  have hm (t) (ht : t ∈ T) (a) (x) (hx : x ∈ S) : mixed a x t = 0 := by
    apply time_zero hT connected timeOrigin _ _ (initMixed a x hx) t ht
    intro s hs
    simpa only [hpn s hs a x hx, zero_div] using dMixed a x hx s hs
  have ha (t) (ht : t ∈ T) (a b) (x) (hx : x ∈ S) : aux a b x t = 0 := by
    apply time_zero hT connected timeOrigin _ _ (initAux a b x hx) t ht
    intro s hs
    have hpp := partial_zero hS _ _ (hpn s hs b) a x hx
    simpa only [hpp, zero_div] using dAux a b x hx s hs
  intro x hx t ht
  refine ⟨hn t ht x hx, fun a => hm t ht a x hx, fun a b => ha t ht a b x hx, ?_⟩
  intro a b
  apply time_zero hT connected timeOrigin _ _ (initTangent a b x hx) t ht
  intro s hs
  have h₁ := partial_zero hS _ _ (hm s hs b) a x hx
  have h₂ := partial_zero hS _ _ (hm s hs a) b x hx
  simpa only [h₁, h₂, ha s hs a b x hx, mul_zero, add_zero, sub_zero] using
    dTangent a b x hx s hs

#print axioms propagate
end
end Conformal49.ConstraintPropagation
