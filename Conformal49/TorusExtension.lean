import Conformal49.LocalFlow
import Conformal49.TorusFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Every smooth Euclidean germ has a smooth periodic extension on the
unit torus. Only a germ is prescribed, so one may use a periodic sine chart
and a smooth extension of its local inverse. -/
namespace Conformal49.TorusExtension
open Set Filter TorusFourier
open scoped Topology ContDiff
noncomputable section

private def sine (z : UnitAddCircle) : ℝ := ((fourier 1 z : ℂ)).im

private theorem continuous_sine : Continuous sine :=
  Complex.continuous_im.comp (fourier (T := (1:ℝ)) 1).continuous

private theorem sine_coe (t : ℝ) : sine (t : UnitAddCircle) = Real.sin (2*Real.pi*t) := by
  rw [sine,fourier_coe_apply]
  have eq : (2*(Real.pi:ℂ)*Complex.I*(↑(1:ℤ):ℂ)*(t:ℂ)/(↑(1:ℝ):ℂ)) = ((2*Real.pi*t : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [eq,Complex.exp_ofReal_mul_I_im]

private theorem local_inverse : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
    (fun t : ℝ => q (Real.sin (2*Real.pi*t)) / (2*Real.pi)) =ᶠ[𝓝 0] id := by
  have ho : IsOpen ({-1,1}ᶜ : Set ℝ) := ((Set.finite_singleton (1:ℝ)).insert (-1)).isClosed.isOpen_compl
  obtain ⟨q,hq,eq⟩ := LocalFlow.smooth_extension ho (Real.contDiffOn_arcsin (n := ∞)) (x := (0:ℝ)) (by norm_num)
  refine ⟨q,hq,?_⟩
  have angle : Tendsto (fun t : ℝ => 2*Real.pi*t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun t : ℝ => (2*Real.pi)*t)).continuousAt (x := 0) |>.tendsto
  have ss : Tendsto (fun t : ℝ => Real.sin (2*Real.pi*t)) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_sin.continuousAt (x := 0)).tendsto.comp angle
  have near := angle (Ioo_mem_nhds (show -(Real.pi/2) < 0 by linarith [Real.pi_pos])
      (show (0:ℝ) < Real.pi/2 by positivity))
  filter_upwards [ss eq, near] with t hh ht
  change q (Real.sin (2*Real.pi*t)) = _ at hh
  rw [hh,Real.arcsin_sin ht.1.le ht.2.le]
  dsimp; field_simp

theorem smooth_germ {Ω : Set X} (op : IsOpen Ω) {f : X → ℂ} (hf : ContDiffOn ℝ ∞ f Ω)
    {x₀ : X} (hx : x₀ ∈ Ω) :
    ∃ F : Field, ContDiff ℝ ∞ (F ∘ descend) ∧ (F ∘ descend) =ᶠ[𝓝 x₀] f := by
  obtain ⟨g,hg,eg⟩ := LocalFlow.smooth_extension op hf hx
  obtain ⟨q,hq,eq⟩ := local_inverse
  let coord (z : Torus) : X := fun i => x₀ i + q (sine (z i - (x₀ i : UnitAddCircle))) / (2*Real.pi)
  let lift (x : X) : X := fun i => x₀ i + q (Real.sin (2*Real.pi*(x i-x₀ i))) / (2*Real.pi)
  have cc : Continuous coord := continuous_pi fun i => continuous_const.add
    ((hq.continuous.comp (continuous_sine.comp ((continuous_apply i).sub continuous_const))).div_const _)
  have matchLift (x : X) : coord (descend x) = lift x := by
    funext i
    change x₀ i + q (sine ((x i - x₀ i : ℝ) : UnitAddCircle)) / _ = _
    rw [sine_coe]
  have ls : ContDiff ℝ ∞ lift := contDiff_pi.mpr fun i => contDiff_const.add
    ((hq.comp (Real.contDiff_sin.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)))).div_const _)
  let F : Field := ⟨g ∘ coord,hg.continuous.comp cc⟩
  have eqf : ((F : Torus → ℂ) ∘ descend) = g ∘ lift := by funext x; exact congrArg g (matchLift x)
  refine ⟨F,eqf ▸ hg.comp ls,?_⟩
  rw [eqf]
  have c (i : Fin 4) : Tendsto (fun x : X => x i - x₀ i) (𝓝 x₀) (𝓝 0) := by
    simpa using (((continuous_apply i).sub (continuous_const : Continuous (fun _ : X => x₀ i))).continuousAt (x := x₀)).tendsto
  have same : ∀ᶠ x in 𝓝 x₀, ∀ i, lift x i = x i := Filter.eventually_all.mpr fun i => by
    filter_upwards [c i eq] with x ex
    change q (Real.sin (2*Real.pi*(x i-x₀ i))) / (2*Real.pi) = x i-x₀ i at ex
    dsimp only [lift]; rw [ex]; abel
  filter_upwards [same,eg] with x ex fg
  rw [Function.comp_apply,show lift x = x from funext ex,fg]

end
end Conformal49.TorusExtension
