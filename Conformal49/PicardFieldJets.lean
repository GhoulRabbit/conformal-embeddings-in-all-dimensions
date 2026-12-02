import Conformal49.PathJetBounds
import Conformal49.FiniteJetProducts
import Conformal49.UniformFlow

/-! Bounds for the Picard operator that uses the actual velocity field.
The order-n bound on its joint time and path derivatives only uses the
field derivatives through n. No bound on the candidate path is needed. -/
namespace Conformal49.PicardFieldJets
open Set Filter PathComposition TimeIntegration PathFlow UniformFlow PhysicalJetBounds
open scoped Topology ContDiff NNReal
noncomputable section
set_option maxHeartbeats 750000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

def drift (f : E → E) (cf : Continuous f) (v : ℝ × Paths E) : Paths E :=
  v.1 • integralVelocity f cf v.2

theorem smooth {f : E → E} (sf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (drift f sf.continuous) := by
  have vs : ContDiff ℝ ∞ (integralVelocity f sf.continuous) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Paths E) (F := Paths E) integralOp).comp (post_smooth sf)
  exact contDiff_fst.smul (vs.comp contDiff_snd)

omit [ProperSpace E] in
theorem contraction {f : E → E} (cf : Continuous f) {K t : ℝ} (hK : 0 ≤ K)
    (lip : ∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) (ht : |t| * K < 1/2) :
    ContractingWith (1/2:ℝ≥0) (fun v => drift f cf (t,v)) := by
  refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  change dist (t • integralVelocity f cf u) (t • integralVelocity f cf v) ≤ _
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |t| * (K*‖u-v‖) := mul_le_mul_of_nonneg_left (velocity_lipschitz cf hK lip u v) (abs_nonneg _)
    _ ≤ (1/2:ℝ)*‖u-v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
    _ = _ := by norm_num

theorem bounded_linear (n : ℕ) (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E → E) (sf : ContDiff ℝ ∞ f) (M : ℝ), 0 ≤ M → JetsOn univ f n M →
      JetsOn (Ioo (-T) T ×ˢ (univ : Set (Paths E))) (drift f sf.continuous) n (C*M) := by
  let b := ContinuousLinearMap.lsmul ℝ ℝ (E := Paths E)
  let t := ContinuousLinearMap.fst ℝ ℝ (Paths E)
  let pr := ContinuousLinearMap.snd ℝ ℝ (Paths E)
  let D := max ‖t‖ T
  let I : Paths E →L[ℝ] Paths E := integralOp
  let U := Ioo (-T) T ×ˢ (univ : Set (Paths E))
  have d0 : 0 ≤ D := (norm_nonneg t).trans (le_max_left ..)
  refine ⟨(‖b‖*(2:ℝ)^n*D)*‖I‖,by positivity,?_⟩
  intro f sf M mn jf
  let v := integralVelocity f sf.continuous
  have sp := post_smooth (K := Time) sf
  have sv : ContDiff ℝ ∞ v := I.contDiff.comp sp
  have jp : JetsOn univ (post f sf.continuous (K := Time)) n M := by
    intro k hk u _
    exact PathJetBounds.post_bound sf u k M mn (fun s => jf k hk _ (mem_univ _))
  have jv := FiniteJetCalculus.linear_left isOpen_univ sp.contDiffOn I n jp
  have pulled : JetsOn U (v ∘ pr) n (‖I‖*M) := by
    intro k hk x hx
    exact (InverseJetBounds.pull_nonexpansive isOpen_univ sv.contDiffOn pr (fun y => norm_snd_le y) k
      (x := x) (mem_univ _)).trans (jv k hk _ (mem_univ _))
  have jt : JetsOn U t n D := FiniteJetProducts.linear t n (le_max_left ..)
    (fun x hx => (abs_lt.mpr hx.1).le.trans (le_max_right ..))
  rw [mul_assoc]
  exact FiniteJetProducts.bilinear (X := ℝ × Paths E) (E := ℝ) (F := Paths E) (Z := Paths E)
    (isOpen_Ioo.prod isOpen_univ) b (f := fun z => z.1) (g := v ∘ pr)
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := Paths E)).contDiffOn
    (sv.comp pr.contDiff).contDiffOn n d0 (mul_nonneg I.opNorm_nonneg mn) jt pulled

theorem bounded (n : ℕ) (T M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E → E) (sf : ContDiff ℝ ∞ f), JetsOn univ f n M →
      JetsOn (Ioo (-T) T ×ˢ (univ : Set (Paths E))) (drift f sf.continuous) n C := by
  obtain ⟨C,cn,estimate⟩ := bounded_linear (E := E) n T
  exact ⟨C*M,mul_nonneg cn mn,fun f sf => estimate f sf M mn⟩

end
end Conformal49.PicardFieldJets
