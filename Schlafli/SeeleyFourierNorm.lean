import Schlafli.SeeleyTorusMeasure

namespace Schlafli.SeeleyNewtonTorus
open MeasureTheory Set SeeleyCube NewtonFourierTail NewtonTorusSmoothing PhysicalMixedEnergy PeriodicTameLimit
open scoped ENNReal NNReal ContDiff
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def factor (k : ℕ) := (‖(unitI⁻¹)^k‖ₑ^2 * ‖(64:ℝ)^k‖ₑ^2)*jac
theorem factor_fin (k : ℕ) : factor k < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top)) (ENNReal.pow_lt_top enorm_lt_top))
    ENNReal.ofReal_lt_top

theorem torusPureBound (f : P → ℂ) (j : Fin 3) (a : Pure j (cube (f ∘ chart))) (k : ℕ) :
    ENNReal.ofReal (TorusPhysicalNorm.integralSq (tiledJet (rawJet f j a) k)) ≤
      factor k * massBox Finset.univ (a.v k) := by
  let b := rawJet f j a
  have et : ∀ z, ‖tiledJet b k z‖ₑ^2 = ‖(unitI⁻¹)^k‖ₑ^2 * ‖tile (b.v k) z‖ₑ^2 := by
    intro z; change ‖(unitI⁻¹)^k * tile (b.v k) z‖ₑ^2 = _
    rw [enorm_mul,mul_pow]
  have er (x : P) : ‖b.v k x‖ₑ^2 = ‖(64:ℝ)^k‖ₑ^2 * ‖a.v k (centered x)‖ₑ^2 := by
    change ‖(64:ℝ)^k • a.v k (centered x)‖ₑ^2 = _; rw [enorm_smul,mul_pow]
  change ENNReal.ofReal (TorusPhysicalNorm.integralSq (tiledJet b k)) ≤ _
  rw [sq_to_integral,massBox,fullLebesgue]
  simp_rw [et]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top enorm_lt_top).ne]
  refine (mul_le_mul_left' (tileMass _ (b.cont k) (raw_supported f j b k)) _).trans_eq ?_
  simp_rw [er]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top enorm_lt_top).ne,centeredMass _ (a.cont k)]
  unfold factor; ring

/-- Source energy on the unit parametrization of the precise Newton cube.
The grade is the sum of the actual squared L² pure derivatives, taken
with product Lebesgue measure restricted in each input coordinate. -/
def sourceGrade (k : ℕ) (f : P → ℂ) (v : ∀ i, Pure i (f ∘ chart)) :=
  ∑ i : Fin 3, grade ∅ (v i) k

theorem fourierEnergyBound (k : ℕ) : ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ (f : P → ℂ) (hf : Continuous f)
    (v : ∀ i, Pure i (f ∘ chart)), ENNReal.ofReal (en k (coeff (field f hf))) ≤ C * sourceGrade k f v := by
  obtain ⟨D,hD,bd⟩ := tensorGrade (E:=ℂ) k
  let cp := ENNReal.ofReal ((4:ℝ)^(2*k))
  let C := cp * (factor 0*D + factor k*D)
  have fin : C<⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (factor_fin _) hD,ENNReal.mul_lt_top (factor_fin _) hD⟩)
  refine ⟨C,fin,fun f hf v => ?_⟩
  let a := fun j => (v j).tensor
  let b := fun j => rawJet f j (a j)
  have hg (l : ℕ) (hl : l≤k) (j : Fin 3) :
      ENNReal.ofReal (TorusPhysicalNorm.integralSq (tiledJet (b j) l)) ≤
        (factor l*D)*grade ∅ (v j) k := by
    have mt : massBox Finset.univ ((a j).v l) ≤ grade Finset.univ (a j) k :=
      Finset.single_le_sum (fun n _ => zero_le (massBox Finset.univ ((a j).v n))) (Finset.mem_range.mpr (by omega))
    refine (torusPureBound _ _ _ _).trans ((mul_le_mul_left' (mt.trans (bd (v j))) _).trans_eq ?_)
    rw [mul_assoc]
  have hz : ENNReal.ofReal (TorusPhysicalNorm.integralSq (field f hf)) ≤ factor 0*D * sourceGrade k f v := by
    rw [← actualField f hf 0 (b 0)]
    exact (hg 0 (Nat.zero_le _) 0).trans (mul_le_mul_left'
      (Finset.single_le_sum (fun j _ => zero_le (grade ∅ (v j) k)) (Finset.mem_univ (0:Fin 3))) _)
  have hp := (TorusPhysicalNorm.sobolev_of_pure k (field f hf) (fun j => tiledJet (b j) k)
    (fun j => tiledIterated f hf j (b j) k)).2
  have nn (w : Field) : 0≤TorusPhysicalNorm.integralSq w := integral_nonneg (fun _ => sq_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hp).trans ?_
  unfold TorusPhysicalNorm.grade
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (nn _) (Finset.sum_nonneg (fun j _ => nn _)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => nn _)]
  change cp * _ ≤ C * _
  unfold C; rw [mul_assoc,add_mul]
  apply mul_le_mul_left'; refine add_le_add hz ?_
  unfold sourceGrade; rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => hg k le_rfl j)

#print axioms fourierEnergyBound
end
end Schlafli.SeeleyNewtonTorus
