import Conformal49.WaveOnPatch
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The scalar Cauchy problem along an amplitude characteristic. -/
namespace Conformal49.RayAmplitude
open Set Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open CharacteristicReduction CharacteristicTransport
open scoped Interval Topology
noncomputable section

private def primitive (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in a..t, f s

private theorem primitive_derivative (a : ℝ) {f : ℝ → ℝ} (h : Continuous f) (t : ℝ) :
    HasDerivAt (primitive a f) (f t) t := (h.integral_hasStrictDerivAt a t).hasDerivAt

private def factor (a : ℝ) (k : ℝ → ℝ) (t : ℝ) := Real.exp (primitive a k t)
private def solve (a u₀ : ℝ) (k g : ℝ → ℝ) (t : ℝ) :=
  (u₀ + primitive a (fun s => factor a k s * g s) t) / factor a k t

private theorem factor_derivative (a : ℝ) {k : ℝ → ℝ} (hk : Continuous k) (t : ℝ) :
    HasDerivAt (factor a k) (factor a k t * k t) t :=
  (primitive_derivative a hk t).exp

private theorem solve_derivative (a u₀ : ℝ) {k g : ℝ → ℝ} (hk : Continuous k) (hg : Continuous g)
    (t : ℝ) : HasDerivAt (solve a u₀ k g) (g t - k t * solve a u₀ k g t) t := by
  have hc : Continuous (factor a k) := continuous_iff_continuousAt.mpr
    fun t => (factor_derivative a hk t).continuousAt
  have hn : factor a k t ≠ 0 := Real.exp_ne_zero _
  have num := (primitive_derivative a (hc.mul hg) t).const_add u₀
  apply (num.div (factor_derivative a hk t) hn).congr_deriv
  unfold solve
  field_simp
  ring

private def clip (a b t : ℝ) := max a (min b t)
private theorem clip_eq {a b t : ℝ} (ht : t ∈ Icc a b) : clip a b t = t := by
  simp [clip,min_eq_right ht.2,max_eq_right ht.1]
private theorem extend_cont {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun t => f (clip a b t)) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩)

/-- Only the coefficient and forcing on the actual closed ray segment enter
the scalar problem. Its solution is unique on that segment, including endpoints. -/
theorem solve_on_segment {a b : ℝ} (hab : a ≤ b) (u₀ : ℝ) {k g : ℝ → ℝ}
    (hk : ContinuousOn k (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∃ u : ℝ → ℝ, u a = u₀ ∧ (∀ t ∈ Icc a b, HasDerivAt u (g t - k t * u t) t) ∧
      ∀ v : ℝ → ℝ, v a = u₀ → (∀ t ∈ Icc a b, HasDerivAt v (g t - k t * v t) t) →
        EqOn v u (Icc a b) := by
  let K (t : ℝ) := k (clip a b t)
  let H (t : ℝ) := g (clip a b t)
  have cK : Continuous K := extend_cont hab hk
  have cH : Continuous H := extend_cont hab hg
  let u := solve a u₀ K H
  have init : u a = u₀ := by simp [u,solve,factor,primitive]
  have du (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt u (g t - k t * u t) t := by
    simpa only [K,H,clip_eq ht] using solve_derivative a u₀ cK cH t
  refine ⟨u,init,du,?_⟩
  intro v iv dv
  let m := factor a K
  have mp (w : ℝ → ℝ) (dw : ∀ t ∈ Icc a b, HasDerivAt w (g t - k t * w t) t)
      (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s => m s * w s) (m t * g t) t := by
    apply ((factor_derivative a cK t).mul (dw t ht)).congr_deriv
    change m t * K t * w t + m t * (g t - k t * w t) = m t * g t
    simp only [K,clip_eq ht]; ring
  have eqn := eq_of_has_deriv_right_eq
    (fun t (ht : t ∈ Ico a b) => (mp v dv t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t (ht : t ∈ Ico a b) => (mp u du t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (fun t ht => (mp v dv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (mp u du t ht).continuousAt.continuousWithinAt) (by rw [iv,init])
  intro t ht
  exact mul_left_cancel₀ (Real.exp_ne_zero _) (eqn t ht)

/-- Uniform stability with respect to initial data and forcing along one ray.
The bound uses only the time, a bound on the scalar coefficient, and the size of the data. -/
theorem segment_bound {a b K M : ℝ} {u k g : ℝ → ℝ}
    (du : ∀ t ∈ Icc a b, HasDerivAt u (g t - k t * u t) t)
    (ck : ∀ t ∈ Icc a b, |k t| ≤ K) (cg : ∀ t ∈ Icc a b, |g t| ≤ M) :
    ∀ t ∈ Icc a b, |u t| ≤ gronwallBound |u a| K M (t-a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le (f' := fun t => g t - k t * u t)
    (fun t ht => (du t ht).continuousAt.continuousWithinAt)
    (fun t ht => (du t (mem_Icc_of_Ico ht)).hasDerivWithinAt) (le_refl _)
  intro t ht
  have h := mem_Icc_of_Ico ht
  change |g t - k t * u t| ≤ K * |u t| + M
  calc
    _ ≤ |g t| + |k t * u t| := abs_sub _ _
    _ ≤ M + K * |u t| := by rw [abs_mul]; exact add_le_add (cg t h) (mul_le_mul_of_nonneg_right (ck t h) (abs_nonneg _))
    _ = _ := add_comm _ _

def drift (G : E → W) (φ : E → ℝ) (x : E) : X := gradient (principalCoefficient G x, differential φ x)
def damping (G : E → W) (φ : E → ℝ) (i j : I) (x : E) : ℝ :=
  left (symbol G φ x) i ⬝ᵥ reducedOperator G (polar G φ i j) x
def source (G : E → W) (φ : E → ℝ) (i : I) (f : E → X) (x : E) : ℝ :=
  left (symbol G φ x) i ⬝ᵥ f x

theorem along_direction (α : E → ℝ) (x v : E) :
    fderiv ℝ α x v = v ⬝ᵥ differential α x := by
  have e : v = ∑ k : I, v k • axis k := by
    ext l; simp [Finset.sum_apply,axis,Pi.single_apply]
  conv_lhs => rw [e,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct,differential,directional]

/-- A scalar amplitude field obeys the transport equation at a point of an
integral curve exactly when its trace has the derivative prescribed by the ray ODE. -/
theorem trace_iff (G : E → W) (φ α : E → ℝ) (i j : I) (f : E → X) {γ : ℝ → E} {t : ℝ}
    (ray : HasDerivAt γ (drift G φ (γ t)) t) (ha : DifferentiableAt ℝ α (γ t)) :
    HasDerivAt (fun s => α (γ s)) (source G φ i f (γ t) - damping G φ i j (γ t) * α (γ t)) t ↔
      scalarTransport G φ α i j (γ t) = source G φ i f (γ t) := by
  have chain := ha.hasFDerivAt.comp_hasDerivAt t ray
  rw [along_direction] at chain
  change _ ↔ α (γ t) * damping G φ i j (γ t) + drift G φ (γ t) ⬝ᵥ differential α (γ t) = _
  constructor
  · intro h
    have e := chain.unique h
    linarith only [e,mul_comm (α (γ t)) (damping G φ i j (γ t))]
  · intro e
    exact chain.congr_deriv (by linarith only [e,mul_comm (α (γ t)) (damping G φ i j (γ t))])

theorem drift_smooth {Ω : Set E} (op : IsOpen Ω) {G : E → W} {φ : E → ℝ}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    (hφ : ContDiffOn ℝ ord φ Ω) : ContDiffOn ℝ ord (drift G φ) Ω := by
  let A := principalCoefficient G
  have a := moving_coefficients_smooth op hg piv
  have d := WaveOnPatch.differential_smooth op hφ
  have adj (u v : I) : ContDiffOn ℝ ord (fun x => (symbol G φ x).adjugate u v) Ω :=
    CharacteristicCharts.cofactor_smooth (CharacteristicCharts.pencil_entries a d) u v
  apply contDiffOn_pi.mpr
  intro k
  change ContDiffOn ℝ ord (fun x => fderiv ℝ polynomial (A x,differential φ x) (0,unitVector k)) Ω
  simp_rw [pencil_derivative]
  exact ContDiffOn.sum fun u _ => ContDiffOn.sum fun v _ =>
    (adj v u).mul (CharacteristicCharts.pencil_entries a (contDiffOn_const (c := unitVector k)) u v)

theorem coefficients_smooth {Ω : Set E} (op : IsOpen Ω) {G : E → W} {φ : E → ℝ}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    (hφ : ContDiffOn ℝ ord φ Ω) {i j : I} (cof : ∀ x ∈ Ω, (symbol G φ x).adjugate i j ≠ 0)
    {f : E → X} (hf : ContDiffOn ℝ ord f Ω) :
    ContDiffOn ℝ ord (damping G φ i j) Ω ∧ ContDiffOn ℝ ord (source G φ i f) Ω := by
  have entries (u v : I) : ContDiffOn ℝ ord (fun x => symbol G φ x u v) Ω :=
    CharacteristicCharts.pencil_entries (moving_coefficients_smooth op hg piv) (WaveOnPatch.differential_smooth op hφ) u v
  obtain ⟨hr,hl⟩ := CharacteristicCharts.polarizations_smooth entries cof
  have hP := WaveOnPatch.operator_smooth op hg piv (V := polar G φ i j) (contDiffOn_pi.mp hr)
  unfold damping source dotProduct
  exact ⟨ContDiffOn.sum (fun k _ => (contDiffOn_pi.mp hl k).mul (contDiffOn_pi.mp hP k)),
    ContDiffOn.sum (fun k _ => (contDiffOn_pi.mp hl k).mul (contDiffOn_pi.mp hf k))⟩

/-- Through each point of a smooth phase patch, construct a transport curve
and the amplitude with any specified initial value. On this ray the amplitude
is unique, with no differentiability assumption on a pre-existing solution. -/
theorem geometric_ray_solution {Ω : Set E} (op : IsOpen Ω) {G : E → W} {φ : E → ℝ}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    (hφ : ContDiffOn ℝ ord φ Ω) {i j : I} (cof : ∀ x ∈ Ω, (symbol G φ x).adjugate i j ≠ 0)
    {f : E → X} (hf : ContDiffOn ℝ ord f Ω) {y : E} (hy : y ∈ Ω) (initial : ℝ) :
    ∃ (γ : ℝ → E) (u : ℝ → ℝ) (T : ℝ), 0 < T ∧ γ 0 = y ∧ u 0 = initial ∧
      (∀ t ∈ Icc 0 T, γ t ∈ Ω ∧ HasDerivAt γ (drift G φ (γ t)) t ∧
        HasDerivAt u (source G φ i f (γ t) - damping G φ i j (γ t) * u t) t) ∧
      ∀ v : ℝ → ℝ, v 0 = initial →
        (∀ t ∈ Icc 0 T, HasDerivAt v (source G φ i f (γ t) - damping G φ i j (γ t) * v t) t) →
        EqOn v u (Icc 0 T) := by
  have sm := (drift_smooth op hg piv hφ).contDiffAt (op.mem_nhds hy)
  obtain ⟨γ,base,δ,hδ,dγ⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt (0:ℝ) (sm.of_le (by simp [ord]))
  have dz := dγ 0 (show (0:ℝ) ∈ Ioo (0-δ) (0+δ) from ⟨by linarith,by linarith⟩)
  have near : γ ⁻¹' Ω ∈ 𝓝 (0:ℝ) := dz.continuousAt.tendsto (op.mem_nhds (base ▸ hy))
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp near
  let T := min s δ / 2
  have hT : 0 < T := half_pos (lt_min hs hδ)
  have ltT : T < min s δ := half_lt_self (lt_min hs hδ)
  have inside (t : ℝ) (ht : t ∈ Icc 0 T) : γ t ∈ Ω :=
    sub (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans_lt (ltT.trans_le (min_le_left _ _))))
  have path (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt γ (drift G φ (γ t)) t :=
    dγ t ⟨by linarith [ht.1],by linarith [ht.2,ltT.trans_le (min_le_right s δ)]⟩
  have cont : ContinuousOn γ (Icc 0 T) := fun t ht => (path t ht).continuousAt.continuousWithinAt
  obtain ⟨ck,cf⟩ := coefficients_smooth op hg piv hφ cof hf
  have k := ck.continuousOn.comp cont inside
  have g := cf.continuousOn.comp cont inside
  obtain ⟨u,u₀,du,unique⟩ := solve_on_segment hT.le initial k g
  exact ⟨γ,u,T,hT,base,u₀,fun t ht => ⟨inside t ht,path t ht,du t ht⟩,unique⟩

end
end Conformal49.RayAmplitude
