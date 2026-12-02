import Conformal49.NewtonLimit

/-! Recover the full bilinear metric identity from its ten entries and
write the Euclidean target in the coordinates of the final statement. -/
namespace Conformal49.NewtonPairing
open Set Filter Metric NewtonFrame NewtonState NewtonOrbit
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourConformalLocal
open scoped ContDiff Topology InnerProductSpace
noncomputable section

private theorem basis_sum (v : E) : (∑ i, v i • axis i) = v := by
  funext j
  simp [Finset.sum_apply,axis,Pi.smul_apply,Pi.single_apply]

private theorem expand (D : E →L[ℝ] W) (v : E) : D v = ∑ i, v i • D (axis i) := by
  calc
    _ = D (∑ i, v i • axis i) := congrArg D (basis_sum v).symm
    _ = _ := by simp

private theorem metric_pair {g : Tensor} {U : Set E} (uo : IsOpen U) {F : E → W} {a : E → ℝ}
    (sf : ContDiffOn ℝ ∞ F U) (sa : ContDiffOn ℝ ∞ a U) (ap : ∀ x ∈ U, 0 < a x)
    (eqn : ∀ x ∈ U, ∀ i j, metricEntry F a x i j = g x i j) :
    ∃ (H : E → Fin 9 → ℝ) (u : E → ℝ), ContDiffOn ℝ ∞ H U ∧ ContDiffOn ℝ ∞ u U ∧
      (∀ x ∈ U, 0 < u x) ∧ Pairing g H u U := by
  let L := (EuclideanSpace.equiv (Fin 9) ℝ).toContinuousLinearMap
  let H := L ∘ F
  have h : ContDiffOn ℝ ∞ H U := L.contDiff.comp_contDiffOn sf
  refine ⟨H,fun x => (a x)⁻¹,h,reciprocal_pairing sa ap ?_⟩
  intro x hx v w
  have deriv : fderiv ℝ H x = L.comp (fderiv ℝ F x) := by
    change fderiv ℝ (L ∘ F) x = _
    rw [fderiv_comp x L.differentiableAt ((sf.contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)),L.fderiv]
  let D := fderiv ℝ F x
  have toInner (y z : W) : (∑ k, L y k*L z k) = ⟪y,z⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact dotProduct_comm _ _
  rw [deriv]
  change a x*(∑ k, L (D v) k*L (D w) k) = _
  rw [toInner,expand D v,expand D w,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have entry : a x*⟪D (axis i),D (axis j)⟫_ℝ = g x i j := eqn x hx i j
  rw [←entry]; ring

theorem small_family (s : Frame) (A : ℕ → ℝ) (an : ∀ n, 0 ≤ A n) :
    ∃ ε > 0, ∀ g : Target s, dataBounds s g A → error s g NewtonPacket.empty 0 ≤ ε →
      ∃ (H : E → Fin 9 → ℝ) (u : E → ℝ), ContDiffOn ℝ ∞ H (ball 0 s.c) ∧
        ContDiffOn ℝ ∞ u (ball 0 s.c) ∧ (∀ x ∈ ball 0 s.c, 0 < u x) ∧ Pairing g.g H u (ball 0 s.c) := by
  obtain ⟨S,hS,ε,ep,solve⟩ := NewtonOrbit.converges s A an
  refine ⟨ε,ep,?_⟩
  intro g gb small
  obtain ⟨F,a,sf,sa,ap,met⟩ := NewtonLimit.realized s g an gb (solve g gb small)
  exact metric_pair isOpen_ball sf sa ap met

end
end Conformal49.NewtonPairing
