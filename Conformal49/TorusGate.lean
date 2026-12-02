import Conformal49.TorusExtension
import Conformal49.PeriodicJets
import Mathlib.MeasureTheory.Measure.Regular

/-! Smooth cutoffs equal to one near the prescribed point and with arbitrarily
small mass for the very Haar measure used by the Fourier coefficients. -/
namespace Conformal49.TorusGate
open Set Filter MeasureTheory UnitAddTorus TorusFourier
open scoped Topology ContDiff ENNReal
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

private theorem haar_point (x : UnitAddCircle) : AddCircle.haarAddCircle {x} = 0 := by
  have eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  rw [← eq,← Metric.closedBall_zero,AddCircle.volume_closedBall]
  norm_num

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : NoAtoms (volume : Measure UnitAddCircle) := ⟨haar_point⟩

abbrev RF := C(Torus,ℝ)
def weighted (χ f : RF) : Field :=
  ⟨fun z => ((χ z * f z : ℝ) : ℂ),Complex.continuous_ofReal.comp (χ.continuous.mul f.continuous)⟩

theorem weighted_sub (χ f g : RF) : weighted χ (f-g) = weighted χ f - weighted χ g := by
  ext z; change (↑(χ z * (f z-g z)) : ℂ) = ↑(χ z*f z)-↑(χ z*g z)
  rw [mul_sub,Complex.ofReal_sub]

theorem weighted_smooth (χ f : RF) (hc : ContDiff ℝ ∞ (χ ∘ descend)) (hf : ContDiff ℝ ∞ (f ∘ descend)) :
    ContDiff ℝ ∞ (weighted χ f ∘ descend) := Complex.ofRealCLM.contDiff.comp (hc.mul hf)

private def j (z : Torus) (i : Fin 4) : ℂ := fourier 1 (z i)
private theorem jc : Continuous j := continuous_pi fun i => (fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply i)
private theorem inj : Function.Injective j := by
  intro z w h; funext i
  apply (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).injective
  apply Subtype.ext
  simpa only [j,fourier_one,AddCircle.homeomorphCircle_apply] using congrFun h i

private theorem js : ContDiff ℝ ∞ (j ∘ descend) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun x : X => fourier 1 ((x i : ℝ) : UnitAddCircle))
  simp_rw [fourier_coe_apply]
  simpa using (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))) :
    ContDiff ℝ ∞ (fun x : X => Complex.exp ((2*(Real.pi:ℂ)*Complex.I) * (↑(x i):ℂ))))

private theorem local_gate {U : Set Torus} (hu : IsOpen U) {z₀ : Torus} (h₀ : z₀ ∈ U) :
    ∃ χ : RF, ContDiff ℝ ∞ (χ ∘ descend) ∧ (χ : Torus → ℝ) =ᶠ[𝓝 z₀] (fun _ => 1) ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ ∀ z ∉ U, χ z = 0 := by
  obtain ⟨V,vo,eq⟩ := (jc.isClosedEmbedding inj).isEmbedding.isInducing.isOpen_iff.mp hu
  have hz : j z₀ ∈ V := (show z₀ ∈ j ⁻¹' V from eq ▸ h₀)
  obtain ⟨f,sub,_,hf,_,one⟩ := exists_smooth_tsupport_subset (vo.mem_nhds hz)
  let χ : RF := ⟨fun z => Real.smoothTransition (2*f (j z)),
    Real.smoothTransition.continuous.comp (continuous_const.mul (hf.continuous.comp jc))⟩
  refine ⟨χ,Real.smoothTransition.contDiff.comp (contDiff_const.mul (hf.comp js)),?_,
    fun z => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  · have near := ((hf.continuous.comp jc).continuousAt (x := z₀)).tendsto
      (Ioi_mem_nhds (show (1/2:ℝ) < f (j z₀) by rw [one]; norm_num))
    filter_upwards [near] with z hz
    exact Real.smoothTransition.one_of_one_le (by change (1/2:ℝ) < f (j z) at hz; linarith)
  · intro z hz
    have off : f (j z) = 0 := by
      by_contra hh
      exact hz (eq ▸ show z ∈ j ⁻¹' V from sub (subset_tsupport f hh))
    simp [χ,off,Real.smoothTransition.zero_of_nonpos]

theorem small (z₀ : Torus) {δ : ℝ} (hd : 0 < δ) :
    ∃ χ : RF, ContDiff ℝ ∞ (χ ∘ descend) ∧ (χ : Torus → ℝ) =ᶠ[𝓝 z₀] (fun _ => 1) ∧
      ∀ (f : RF) k, ‖coeff (weighted χ f) k‖ ≤ δ * ‖f‖ := by
  obtain ⟨U,sub,op,mu⟩ := ({z₀}:Set Torus).exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal δ)
    (by simpa using ENNReal.ofReal_pos.mpr hd)
  obtain ⟨χ,hχ,near,bnd,off⟩ := local_gate op (sub (mem_singleton z₀))
  refine ⟨χ,hχ,near,?_⟩
  intro f k
  change ‖∫ z : Torus, mFourier (-k) z * (↑(χ z*f z):ℂ)‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ z : Torus, U.indicator (fun _ : Torus => ‖f‖) z := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ((integrable_const _).indicator op.measurableSet)
      refine Filter.Eventually.of_forall fun z => ?_
      change ‖mFourier (-k) z * (↑(χ z*f z):ℂ)‖ ≤ U.indicator _ z
      rw [norm_mul,m_norm,one_mul,Complex.norm_real,norm_mul]
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg (bnd z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (bnd z).2).trans (f.norm_coe_le_norm z)
      · simp [off z hz,indicator_of_not_mem hz]
    _ = volume.real U * ‖f‖ := by rw [integral_indicator op.measurableSet,setIntegral_const,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.toReal_lt_of_lt_ofReal mu).le (norm_nonneg _)

end
end Conformal49.TorusGate
