import Conformal49.OperatorEntries
import Conformal49.OscillatoryExpansion

/-! Ordered differential cofactors for the moving four-by-four geometric system. -/
namespace Conformal49.GeometricCofactor
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily OscillatoryWords OperatorEntries
open scoped Topology ContDiff
noncomputable section
abbrev I := Fin 4
abbrev Perm3 := Equiv.Perm (Fin 3)

def weight (j ν : I) (σ : Perm3) : ℝ := (-1 : ℝ)^(ν.val+j.val) * ((Equiv.Perm.sign σ : ℤ) : ℝ)

def minor (G : E → W) (j ν : I) (σ : Perm3) : List Op :=
  [entry G (ν.succAbove (σ 0)) (j.succAbove 0),entry G (ν.succAbove (σ 1)) (j.succAbove 1),
    entry G (ν.succAbove (σ 2)) (j.succAbove 2)]

def term (G : E → W) (i j ν : I) (σ : Perm3) := entry G i j :: minor G j ν σ

theorem term_smooth {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (inside : ∀ z ∈ U, z.2.1 ∈ Ω)
    (i j ν : I) (σ : Perm3) : ∀ p ∈ term G i j ν σ, Op.SmoothOn p U := by
  intro p h
  simp only [term,minor,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact entry_smooth op hg piv inside _ _

theorem minor_symbol (G : E → W) (j ν : I) (z : TimePhase) (ξ : X) :
    ∑ σ : Perm3, weight j ν σ * symbol (minor G j ν σ) z ξ =
      (pencil (principalCoefficient G z.2.1) ξ).adjugate j ν := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_apply',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [weight,minor,symbol,symbol_entry,Fin.prod_univ_three,Matrix.submatrix_apply,mul_one]
  ring

theorem scalar_symbol (G : E → W) (i ν : I) (z : TimePhase) (ξ : X) :
    ∑ j : I, ∑ σ : Perm3, weight j ν σ * symbol (term G i j ν σ) z ξ =
      if i = ν then PhaseRays.energy G (z.2.1,ξ) else 0 := by
  let M := pencil (principalCoefficient G z.2.1) ξ
  calc
    _ = ∑ j, M i j * M.adjugate j ν := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← minor_symbol G j ν z ξ,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [term,symbol,symbol_entry,M]
      ring
    _ = (M * M.adjugate) i ν := rfl
    _ = _ := by rw [Matrix.mul_adjugate]; by_cases h : i=ν <;> simp [h,Matrix.one_apply,M,PhaseRays.energy,polynomial]

/-- The transport velocity after differential cofactor multiplication is scalar
as well: off-diagonal differentiated amplitudes cancel exactly. -/
theorem scalar_velocity (G : E → W) (i ν : I) (z : TimePhase) (ξ : X) :
    ∑ j : I, ∑ σ : Perm3, weight j ν σ • velocity (term G i j ν σ) z ξ =
      if i = ν then gradient (principalCoefficient G z.2.1,ξ) else 0 := by
  let A := principalCoefficient G z.2.1
  let f (η : X) := ∑ j : I, ∑ σ : Perm3, weight j ν σ * symbol (term G i j ν σ) z η
  let D : X →L[ℝ] ℝ := ∑ j : I, ∑ σ : Perm3, weight j ν σ • covectorMap (velocity (term G i j ν σ) z ξ)
  have df : HasFDerivAt f D ξ := HasFDerivAt.sum fun j _ => HasFDerivAt.sum
    fun σ _ => (symbol_derivative (term G i j ν σ) z ξ).const_mul (weight j ν σ)
  have rhs : f = fun η => if i=ν then polynomial (A,η) else 0 := funext (scalar_symbol G i ν z)
  have hp : HasFDerivAt (fun η : X => polynomial (A,η))
      ((fderiv ℝ polynomial (A,ξ)).comp (ContinuousLinearMap.inr ℝ Coeff X)) ξ :=
    (polynomial_smooth.differentiable le_rfl (A,ξ)).hasFDerivAt.comp ξ
      ((hasFDerivAt_const A ξ).prodMk (hasFDerivAt_id ξ))
  funext k
  have eval (u : X) : covectorMap u (unitVector k) = u k := by simp [covectorMap_apply,dotProduct,unitVector]
  have value : D (unitVector k) = (∑ j : I, ∑ σ : Perm3, weight j ν σ • velocity (term G i j ν σ) z ξ) k := by
    simp only [D,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,eval,Finset.sum_apply,Pi.smul_apply]
  rw [← value]
  by_cases h : i=ν
  · simp only [h,if_true] at rhs ⊢
    rw [rhs] at df
    exact congrArg (fun L : X →L[ℝ] ℝ => L (unitVector k)) (df.unique hp)
  · simp only [if_neg h] at rhs ⊢
    rw [rhs] at df
    exact congrArg (fun L : X →L[ℝ] ℝ => L (unitVector k)) (df.unique (hasFDerivAt_const (0:ℝ) ξ))

def damping (G : E → W) (S : TimePhase → ℝ) (z : TimePhase) (i ν : I) :=
  ∑ j : I, ∑ σ : Perm3, weight j ν σ * transport (term G i j ν σ) S (fun _ => 1) z

theorem scalar_transport {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U)
    (u : I → TimePhase → ℝ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U) {z : TimePhase} (hz : z ∈ U) (i : I) :
    ∑ ν : I, ∑ j : I, ∑ σ : Perm3, weight j ν σ * transport (term G i j ν σ) S (u ν) z =
      (∑ ν : I, damping G S z i ν * u ν z) +
      fderiv ℝ (u i) z (spatial (gradient (principalCoefficient G z.2.1,covector S z))) := by
  let g := gradient (principalCoefficient G z.2.1,covector S z)
  have row (ν : I) :
      ∑ j : I, ∑ σ : Perm3, weight j ν σ * transport (term G i j ν σ) S (u ν) z =
        damping G S z i ν * u ν z + if i=ν then fderiv ℝ (u ν) z (spatial g) else 0 := by
    let d := (fderiv ℝ (u ν) z).comp spatial
    have vec := congrArg d (scalar_velocity G i ν z (covector S z))
    simp only [map_sum,map_smul,smul_eq_mul] at vec
    have diag : d (if i=ν then g else 0) = if i=ν then fderiv ℝ (u ν) z (spatial g) else 0 := by
      by_cases b : i=ν <;> simp [b,d,ContinuousLinearMap.comp_apply]
    rw [← diag,← vec]
    simp only [damping,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro σ _
    rw [transport_formula uo _ (term_smooth op hg piv inside _ _ _ _) hs (hu ν) hz]
    change _ = _ + weight j ν σ * (fderiv ℝ (u ν) z) (spatial _)
    ring
  simp_rw [row,Finset.sum_add_distrib]
  simp [g]

end
end Conformal49.GeometricCofactor
