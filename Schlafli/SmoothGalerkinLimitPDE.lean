import Schlafli.SmoothGalerkinLimit

namespace Schlafli.SmoothGalerkinLimitPDE
open Set MeasureTheory UnitAddTorus Filter PhysicalGalerkin SmoothGalerkinLimit
open scoped Topology Interval
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance : (volume : Measure UnitAddCircle).IsOpenPosMeasure := inferInstanceAs AddCircle.haarAddCircle.IsOpenPosMeasure

def slice {a b : ℝ} (ab : a ≤ b) (u : Slab a b) (t : ℝ) : Field :=
  u.curry (projIcc a b ab t)

theorem sliceC {a b : ℝ} (ab : a ≤ b) (u : Slab a b) : Continuous (slice ab u) :=
  u.curry.continuous.comp continuous_projIcc

theorem sliceL {a b : ℝ} (ab : a ≤ b) (t : ℝ) : Continuous (fun u : Slab a b => slice ab u t) :=
  (continuous_eval_const _).comp ContinuousMap.continuous_curry

def integral {a b : ℝ} (ab : a ≤ b) (t : ℝ) : Slab a b →L[ℝ] Field :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ s in a..t, slice ab v s
      map_add' := by
        intro x y
        change (∫ s in a..t,slice ab x s + slice ab y s) = _
        exact intervalIntegral.integral_add ((sliceC ab x).intervalIntegrable _ _) ((sliceC ab y).intervalIntegrable _ _)
      map_smul' := by
        intro c x; change (∫ s in a..t, c • slice ab x s) = _
        rw [intervalIntegral.integral_smul]; rfl } |t-a| (by
          intro v
          have hh (r : ℝ) : ‖slice ab v r‖ ≤ ‖v‖ :=
            (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => v.norm_coe_le_norm _
          exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hh s) |>.trans_eq (mul_comm _ _))

theorem coeff_ext {u v : Field} (h : ∀ k, coeff k u=coeff k v) : u=v := by
  apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) volume
  apply mFourierBasis.repr.injective
  ext k
  simpa only [HilbertBasis.repr_apply_apply] using h k

/-- Any modewise projected evolution whose unfiltered right-hand sides
converge uniformly on the physical slab passes to the true unprojected
equation in C(T²). The data can converge; exact projected initialization
at every cutoff is unnecessary. No convergence of time derivatives of
the truncated physical fields is required. -/
theorem equation {a b : ℝ} (ab : a ≤ b) (uN gN : ℕ → Slab a b) (u g : Slab a b)
    (σ : ℕ → Mode → ℂ) (approx : ∀ k, Tendsto (fun n => σ n k) atTop (𝓝 1))
    (cu : Tendsto uN atTop (𝓝 u)) (cg : Tendsto gN atTop (𝓝 g))
    (ode : ∀ n k t, t ∈ Icc a b → HasDerivWithinAt (fun r => coeff k (slice ab (uN n) r))
      (σ n k*coeff k (slice ab (gN n) t)) (Icc a b) t) :
    (∀ t ∈ Icc a b, slice ab u t = slice ab u a + integral ab t g) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (slice ab u) (slice ab g t) (Icc a b) t := by
  have ret (t : ℝ) (ht : t ∈ Icc a b) : slice ab u t = slice ab u a + integral ab t g := by
    apply coeff_ext
    intro k
    have iden (n : ℕ) : coeff k (slice ab (uN n) t) - coeff k (slice ab (uN n) a)
        = σ n k * coeff k (integral ab t (gN n)) := by
      have c := (coeff k).continuous.comp (sliceC ab (gN n))
      have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (f:=fun r => coeff k (slice ab (uN n) r))
        ((coeff k).continuous.comp (sliceC ab (uN n))).continuousOn
        (fun r hr => (ode n k r ⟨hr.1.le,(hr.2.trans_le ht.2).le⟩).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))) ((continuous_const.mul c).intervalIntegrable _ _)
      rw [←ft,intervalIntegral.integral_const_mul]
      congr 1
      exact ((coeff k).restrictScalars ℝ).intervalIntegral_comp_comm ((sliceC ab (gN n)).intervalIntegrable _ _)
    have l := (((coeff k).continuous.comp (sliceL ab t)).tendsto _ |>.comp cu).sub
      (((coeff k).continuous.comp (sliceL ab a)).tendsto _ |>.comp cu)
    have r := (approx k).mul ((((coeff k).continuous.comp (integral ab t).continuous).tendsto _).comp cg)
    have eq := tendsto_nhds_unique (l.congr iden) r
    rw [one_mul] at eq
    rw [map_add]; exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  refine ⟨ret,fun t ht => ?_⟩
  have ft := intervalIntegral.integral_hasDerivAt_right ((sliceC ab g).intervalIntegrable a t)
    (sliceC ab g).aestronglyMeasurable.stronglyMeasurableAtFilter (sliceC ab g).continuousAt
  exact (ft.const_add (slice ab u a)).hasDerivWithinAt.congr_of_mem ret ht

#print axioms equation
end
end Schlafli.SmoothGalerkinLimitPDE