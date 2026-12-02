import Schlafli.ConcreteNewtonStageTails
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Schlafli.NewtonBandTriangle
open NewtonTorusSmoothing NewtonFourierTail ConcreteNewtonStage UnitAddTorus MeasureTheory
open scoped BigOperators
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def analysis := (mFourierBasis (d:=Fin 3)).repr.toLinearEquiv.toLinearMap.comp
  (ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure Torus) ℂ).toLinearMap
private theorem coeff_eq (f : Field) (k : Mode) : analysis f k=coeff f k := by
  change mFourierBasis.repr (ContinuousMap.toLp (E:=ℂ) 2 volume ℂ f) k = _
  rw [mFourierBasis_repr,mFourierCoeff_toLp]; rfl

def coord {T : ℝ} (j : ℕ) (f : Field) : EuclideanSpace ℂ ↥(modes T) :=
  (WithLp.equiv 2 _).symm (fun k : ↥(modes T) => (weight k.val : ℂ)^j * coeff f k.val)

theorem coord_norm {T : ℝ} (j : ℕ) (f : Field) (hf : banded T f) :
    ‖coord (T:=T) j f‖ = normAt j f := by
  rw [EuclideanSpace.norm_eq]
  unfold normAt sob
  congr 1
  rw [tsum_eq_sum (s:=modes T) (fun k hk => by
    simp [mass,hf k (lt_of_not_ge (fun h => hk ((mem_modes k T).mpr h)))])]
  have cell (q : ↥(modes T)) : ‖coord (T:=T) j f q‖^2 = mass j (coeff f) q.val := by
    change ‖(weight q.val : ℂ)^j*coeff f q.val‖^2=_
    simp only [mass,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)]
  simp only [cell,Finset.sum_coe_sort]

/-- No growth in the number of steps occurs when changing the cumulative
guard (sum of increment norms) to the norm of the actual finite background. -/
theorem finite {I : Type*} (s : Finset I) (f : I → Field) (T : ℝ) (j : ℕ)
    (band : ∀ i∈s, banded T (f i)) :
    normAt j (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normAt j (f i) := by
  classical
  have sumcoeff (k : Mode) : coeff (∑ i ∈ s,f i) k = ∑ i ∈ s,coeff (f i) k := by
    simp only [← coeff_eq,map_sum,lp.coeFn_sum,Finset.sum_apply]
  have full : banded T (∑ i ∈ s, f i) := fun k hk =>
    (sumcoeff k).trans (Finset.sum_eq_zero fun i hi => band i hi k hk)
  rw [← coord_norm j _ full]
  have eq : coord (T:=T) j (∑ i ∈ s, f i) = ∑ i ∈ s, coord (T:=T) j (f i) := by
    ext k
    change (weight k.val : ℂ)^j*coeff _ k.val = _
    rw [sumcoeff,Finset.mul_sum]
    let pr : EuclideanSpace ℂ ↥(modes T) →ₗ[ℂ] ℂ := PiLp.projₗ (𝕜:=ℂ) (β:=fun _ : ↥(modes T) => ℂ) 2 k
    exact (map_sum pr (fun i => coord (T:=T) j (f i)) s).symm
  rw [eq]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i hi => coord_norm _ _ (band i hi))

theorem ambient_guard (θ : ℕ → ℝ) (v : ℕ → Field) (n : ℕ) (T : ℝ) (j : ℕ)
    (earlier : ∀ i < n, θ i ≤ T) :
    normAt j (ambient θ v n) ≤ ∑ i ∈ Finset.range n, normAt j (smooth (θ i) (v i)) := by
  apply finite (T:=T)
  intro i hi k hk
  rw [coeff_smooth,low,if_neg (not_le.mpr ((earlier i (Finset.mem_range.mp hi)).trans_lt hk))]

#print axioms ambient_guard
end
end Schlafli.NewtonBandTriangle
