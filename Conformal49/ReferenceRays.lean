import Conformal49.ReferenceFlowJets
import Mathlib.Analysis.ODE.PicardLindelof

/-! Existence and energy conservation for rays of the actual geometric operator. -/
namespace Conformal49.ReferenceRays

open Set Filter Schlafli Schlafli.FourSymbolStability Schlafli.FourHamiltonSpeed
open Schlafli.FourDimReconstruction (E W ord principalCoefficient pivot)
open ReferenceFlow (IsHamiltonCurve)
open scoped Topology
noncomputable section

abbrev PhaseSpace := E × E

def hamiltonian (G : E → W) (p : PhaseSpace) : ℝ := normalized (principalCoefficient G p.1) p.2

def field (H : PhaseSpace → ℝ) (p : PhaseSpace) : PhaseSpace :=
  (fun i => fderiv ℝ H p (0,unitVector i), fun i => - fderiv ℝ H p (unitVector i,0))

private theorem dot_pos {ξ : E} (hn : ξ ≠ 0) : 0 < dot ξ ξ := by
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (ξ j))
    ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

private theorem smooth_hamiltonian {U : Set E} (ho : IsOpen U) {G : E → W}
    (hg : ContDiffOn ℝ ord G U) (reg : ∀ x ∈ U, (pivot G x).det ≠ 0)
    {p : PhaseSpace} (hx : p.1 ∈ U) (hn : p.2 ≠ 0) : ContDiffAt ℝ ord (hamiltonian G) p := by
  have hpoly := (FourDimReconstruction.moving_determinant_smooth ho hg reg).contDiffAt
    ((ho.prod isOpen_univ).mem_nhds (show p ∈ U ×ˢ univ from ⟨hx,trivial⟩))
  have q : ContDiff ℝ ord (fun z : PhaseSpace => dot z.2 z.2) := by
    unfold dot
    apply ContDiff.sum
    intro i _
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_snd).mul ((contDiff_apply ℝ ℝ i).comp contDiff_snd)
  have rad : ContDiffAt ℝ ord (fun z : PhaseSpace => radius z.2) p :=
    q.contDiffAt.sqrt (dot_pos hn).ne'
  exact hpoly.div (rad.pow 3) (pow_ne_zero _ (Real.sqrt_pos_of_pos (dot_pos hn)).ne')

private theorem smooth_field {H : PhaseSpace → ℝ} {p : PhaseSpace} (hs : ContDiffAt ℝ ord H p) :
    ContDiffAt ℝ 1 (field H) p := by
  have df := hs.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  exact (contDiffAt_pi.mpr fun i => df.clm_apply (g := fun _ => ((0:E),unitVector i)) contDiffAt_const).prodMk
    (contDiffAt_pi.mpr fun i => (df.clm_apply (g := fun _ => (unitVector i,(0:E))) contDiffAt_const).neg)

private theorem direction_line (u v : E) : HasDerivAt (along u v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [along] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (u i))

private theorem line_origin (u v : E) : along u v 0 = u := by ext i; simp [along]

private theorem field_position {G : E → W} {p : PhaseSpace} (dh : DifferentiableAt ℝ (hamiltonian G) p) :
    (field (hamiltonian G) p).1 = velocity (principalCoefficient G p.1) p.2 := by
  funext i
  exact (dh.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    ((hasDerivAt_const 0 p.1).prodMk (direction_line p.2 (unitVector i))) (by simp [line_origin])).deriv.symm

private theorem field_frequency {G : E → W} {p : PhaseSpace} (dh : DifferentiableAt ℝ (hamiltonian G) p) :
    (field (hamiltonian G) p).2 = fun i =>
      - deriv (fun s => normalized (principalCoefficient G (along p.1 (unitVector i) s)) p.2) 0 := by
  funext i
  exact congrArg Neg.neg (dh.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    ((direction_line p.1 (unitVector i)).prodMk (hasDerivAt_const 0 p.2)) (by simp [line_origin])).deriv.symm

theorem field_conserves (H : PhaseSpace → ℝ) (p : PhaseSpace) :
    fderiv ℝ H p (field H p) = 0 := by
  let D := fderiv ℝ H p
  have dec (v : PhaseSpace) : v = ∑ i : Fin 4, (v.1 i • (unitVector i,(0:E)) + v.2 i • ((0:E),unitVector i)) := by
    ext1
    · ext j; simp [Prod.fst_sum,Finset.sum_apply,unitVector,Pi.smul_apply,smul_eq_mul]
    · ext j; simp [Prod.snd_sum,Finset.sum_apply,unitVector,Pi.smul_apply,smul_eq_mul]
  change D (field H p) = 0
  conv_lhs => rw [dec (field H p), map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [map_add, map_smul, smul_eq_mul, field, D]
  ring

private theorem local_curve {D : Set PhaseSpace} (op : IsOpen D) {p : PhaseSpace} (mem : p ∈ D)
    {H : PhaseSpace → ℝ} (smooth : ∀ z ∈ D, ContDiffAt ℝ ord H z) :
    ∃ γ : ℝ → PhaseSpace, γ 0 = p ∧ ∃ T : ℝ, 0 < T ∧
      ∀ t ∈ Icc 0 T, γ t ∈ D ∧ HasDerivAt γ (field H (γ t)) t ∧ H (γ t) = H p := by
  obtain ⟨γ,initial,δ,hδ,sol⟩ :=
    exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt (0:ℝ) (smooth_field (smooth p mem))
  have t0 : (0:ℝ) ∈ Ioo (0-δ) (0+δ) := ⟨by linarith,by linarith⟩
  have near : γ ⁻¹' D ∈ 𝓝 (0:ℝ) :=
    (sol 0 t0).continuousAt.tendsto (op.mem_nhds (initial ▸ mem))
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp near
  let T := min s δ / 2
  have small : 0 < min s δ := lt_min hs hδ
  have hT : 0 < T := half_pos small
  have low : T < s := (half_lt_self small).trans_le (min_le_left _ _)
  have up : T < δ := (half_lt_self small).trans_le (min_le_right _ _)
  have stays (t : ℝ) (ht : t ∈ Icc 0 T) : γ t ∈ D :=
    sub (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans_lt low))
  have eqn (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt γ (field H (γ t)) t :=
    sol t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have dh (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun w => H (γ w)) 0 t := by
    have der := ((smooth _ (stays t ht)).differentiableAt (by simp [ord])).hasFDerivAt.comp_hasDerivAt t (eqn t ht)
    simpa only [field_conserves] using der
  have const := constant_of_has_deriv_right_zero
    (fun t ht => (dh t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dh t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
  exact ⟨γ,initial,T,hT,fun t ht => ⟨stays t ht,eqn t ht,(const t ht).trans (congrArg H initial)⟩⟩

/-- Through every nonzero covector over a regular point of the chart there is a
genuine local Hamilton trajectory of the geometric operator, with constant energy. -/
theorem local_ray {U : Set E} (ho : IsOpen U) {G : E → W}
    (hg : ContDiffOn ℝ ord G U) (reg : ∀ x ∈ U, (pivot G x).det ≠ 0)
    {y η : E} (hy : y ∈ U) (hn : η ≠ 0) :
    ∃ x ξ : ℝ → E, x 0 = y ∧ ξ 0 = η ∧ ∃ T : ℝ, 0 < T ∧ IsHamiltonCurve G T x ξ ∧
      ∀ t ∈ Icc 0 T, x t ∈ U ∧ hamiltonian G (x t,ξ t) = hamiltonian G (y,η) := by
  let D := U ×ˢ {k : E | k ≠ 0}
  have dop : IsOpen D := ho.prod isOpen_ne
  have ok : (y,η) ∈ D := ⟨hy,hn⟩
  have smooth (p : PhaseSpace) (hp : p ∈ D) := smooth_hamiltonian ho hg reg hp.1 hp.2
  obtain ⟨γ,initial,T,hT,curve⟩ := local_curve dop ok smooth
  refine ⟨fun t => (γ t).1,fun t => (γ t).2,congrArg Prod.fst initial,congrArg Prod.snd initial,
    T,hT,⟨fun t ht => (curve t ht).1.2,?_,?_⟩,fun t ht => ⟨(curve t ht).1.1,(curve t ht).2.2⟩⟩
  · intro t ht
    have vel := field_position ((smooth _ (curve t ht).1).differentiableAt (by simp [ord]))
    rw [← vel]
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (curve t ht).2.1
  · intro t ht
    have mom := field_frequency ((smooth _ (curve t ht).1).differentiableAt (by simp [ord]))
    rw [← mom]
    exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (curve t ht).2.1

private theorem energy_zero_iff (G : E → W) {x ξ : E} (hn : ξ ≠ 0) :
    hamiltonian G (x,ξ) = 0 ↔ polynomial (principalCoefficient G x,ξ) = 0 := by
  have hr : radius ξ ≠ 0 := (Real.sqrt_pos_of_pos (dot_pos hn)).ne'
  change polynomial (principalCoefficient G x,ξ) / (radius ξ)^3 = 0 ↔ _
  simp only [div_eq_zero_iff, pow_ne_zero 3 hr, or_false]

/-- On the common geometric ball, each nearby smooth background has a ray
through every nonzero covector, and a covector is characteristic along it
exactly when the initial covector is characteristic. -/
theorem characteristic_rays_of_nearby_backgrounds {O F a} (h : ReferenceFourOriginal.Reference O F a) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ Metric.ball (0:E) r ⊆ ReferenceOperator.splitChart ⁻¹' O ∧
      ∀ (G : E → W), ContDiffOn ℝ ord G (Metric.ball (0:E) r) →
        (∀ z ∈ Metric.ball (0:E) r, dist (ReferenceNeighborhood.jet G z)
          (ReferenceNeighborhood.jet (ReferenceOperator.inChart F) z) < ε) →
        ∀ y ∈ Metric.ball (0:E) r, ∀ η : E, η ≠ 0 →
          ∃ x ξ : ℝ → E, x 0 = y ∧ ξ 0 = η ∧ ∃ T : ℝ, 0 < T ∧ IsHamiltonCurve G T x ξ ∧
            ∀ t ∈ Icc 0 T, x t ∈ Metric.ball (0:E) r ∧
              (polynomial (principalCoefficient G (x t),ξ t) = 0 ↔ polynomial (principalCoefficient G y,η) = 0) := by
  have hn : unitSet.Nonempty := ⟨unitVector 0, by simp [unitSet,dot,unitVector]⟩
  have hz : (0:X) ∉ unitSet := by simp [unitSet,dot]
  obtain ⟨r,ε,_,hr,he,_,dom,stable⟩ :=
    ReferenceNeighborhood.fixed_ball_of_reference h compact_unitSet hn hz
  refine ⟨r,ε,hr,he,dom,?_⟩
  intro G sm close y hy η nonzero
  have reg (z : E) (hz : z ∈ Metric.ball (0:E) r) : (pivot G z).det ≠ 0 :=
    abs_pos.mp ((div_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_lt (stable G z hz (close z hz)).1)
  obtain ⟨x,ξ,ix,iξ,T,hT,path,energy⟩ := local_ray Metric.isOpen_ball sm reg hy nonzero
  refine ⟨x,ξ,ix,iξ,T,hT,path,?_⟩
  intro t ht
  obtain ⟨inside,conserved⟩ := energy t ht
  refine ⟨inside,?_⟩
  rw [← energy_zero_iff G (path.1 t ht), ← energy_zero_iff G nonzero, conserved]

end
end Conformal49.ReferenceRays

