import Schlafli.PrincipalRateBound
import Schlafli.GeometricFourierPencil

namespace Schlafli.GeometricLatticeBounds
open FourierCoupling SpatialAdjoint
noncomputable section
private theorem size_box (b : Freq) :
    size b ≤ 2*((max b.1.natAbs b.2.natAbs : ℕ):ℝ) := by
  simp only [size, Nat.cast_max, Int.cast_natAbs, Int.cast_abs]
  linarith [le_max_left |(b.1:ℝ)| |(b.2:ℝ)|, le_max_right |(b.1:ℝ)| |(b.2:ℝ)|]

private theorem mass_one (A : Channel → Operator) {C : ℝ} (hc : 0 ≤ C)
    (dec : ∀ j b, ‖A (j,b)‖ ≤ C * FourierSchur.latticeWeight 4 b) (j : Fin 2) (b : Freq) :
    mass A (j,b) ≤ (4*C)*FourierSchur.latticeWeight 3 b := by
  let r := FourierSchur.latticeWeight
  have rev : r 4 (-b) = r 4 b := by simp [r,FourierSchur.latticeWeight]
  have adj : ‖adjCoeff A (j,b)‖ ≤ C*r 4 b := by
    simp only [adjCoeff,LinearIsometryEquiv.norm_map]
    exact (dec j (-b)).trans_eq (congrArg (C * ·) rev)
  have w0 := FourierSchur.latticeWeight_nonneg 4 b
  have sz : 0 ≤ size b := by unfold size; positivity
  have s := size_box b
  have lift : (1+((max b.1.natAbs b.2.natAbs : ℕ):ℝ))*r 4 b=r 3 b := by
    unfold r FourierSchur.latticeWeight
    have hp : 0 < 1+((max b.1.natAbs b.2.natAbs : ℕ):ℝ) := by positivity
    field_simp
    ring
  calc
    mass A (j,b) ≤ size b*(C*r 4 b) + (1+size b)*(C*r 4 b) :=
      add_le_add (mul_le_mul_of_nonneg_left (dec j b) sz)
        (mul_le_mul_of_nonneg_left adj (by linarith))
    _ ≤ 4*C*((1+((max b.1.natAbs b.2.natAbs : ℕ):ℝ))*r 4 b) := by
      have l : 1+2*size b ≤ 4*(1+((max b.1.natAbs b.2.natAbs : ℕ):ℝ)) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right l (mul_nonneg hc w0)]
    _ = _ := by rw [lift]

theorem coefficient_mass (A : Channel → Operator) {C : ℝ} (hc : 0 ≤ C)
    (dec : ∀ j b, ‖A (j,b)‖ ≤ C * FourierSchur.latticeWeight 4 b) :
    Summable (mass A) := by
  apply (summable_prod_of_nonneg (f:=mass A) (fun c => by unfold mass size; positivity)).2
  refine ⟨fun j => ?_, (hasSum_fintype _).summable⟩
  exact ((FourierSchur.latticeWeight_summable (by decide : 3 ≤ 3)).mul_left (4*C)).of_nonneg_of_le
    (fun b => by unfold mass size; positivity) (mass_one A hc dec j)

theorem massA_tsum_le (A : Channel → Operator) {C : ℝ} (hc : 0 ≤ C)
    (dec : ∀ j b, ‖A (j,b)‖ ≤ C * FourierSchur.latticeWeight 4 b) :
    (∑' c, mass A c) ≤ 8*C*(∑' b, FourierSchur.latticeWeight 3 b) := by
  have sm := coefficient_mass A hc dec
  have rr := FourierSchur.latticeWeight_summable (by decide : 3 ≤ 3)
  have bound (j : Fin 2) : (∑' b, mass A (j,b)) ≤ (4*C)*(∑' b, FourierSchur.latticeWeight 3 b) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (mass_one A hc dec j) (sm.prod_factor j) (rr.mul_left (4*C))
  rw [sm.tsum_prod,tsum_fintype,Fin.sum_univ_two]
  linarith [bound 0,bound 1]

theorem P_le (A : Channel → Operator) {C : ℝ} (hc : 0 ≤ C)
    (dec : ∀ j b, ‖A (j,b)‖ ≤ C * FourierSchur.latticeWeight 4 b) (m k : Freq) :
    ‖PrincipalRateBound.P A m k‖ ≤ (2*C)*CutoffCommutator.weight k*FourierSchur.latticeWeight 4 (m-k) := by
  have cell (j : Fin 2) : ‖lCell A j m k‖ ≤ CutoffCommutator.weight k*(C*FourierSchur.latticeWeight 4 (m-k)) := by
    have hf : |freq j k| ≤ CutoffCommutator.weight k := by
      unfold CutoffCommutator.weight CutoffCommutator.coord freq
      rw [Prod.norm_def]
      simp only [Real.norm_eq_abs]
      split <;> linarith [le_max_left |(k.1:ℝ)| |(k.2:ℝ)|,le_max_right |(k.1:ℝ)| |(k.2:ℝ)|]
    have hn (z : ℂ) (Q : Operator) : ‖z • Q‖ = ‖z‖ * ‖Q‖ := norm_smul z Q
    rw [lCell,hn,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hf (dec j _) (norm_nonneg _) (by unfold CutoffCommutator.weight; positivity)
  rw [PrincipalRateBound.P, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (cell 0) (cell 1)).trans_eq (by ring))
#print axioms massA_tsum_le
#print axioms P_le
end
end Schlafli.GeometricLatticeBounds
