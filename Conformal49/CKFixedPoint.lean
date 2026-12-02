import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The scaled coefficient equation has solutions converging in the Banach
space of coefficients. Squaring the dilation parameter makes the derivative
of the whole residual the identity at zero. -/
namespace Conformal49.CKSeries
noncomputable section
open Set Filter
open scoped Topology ContDiff
variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def scaledArgs (a b : A) (L M : V →L[ℝ] A) (s : ℝ) (v : V) : A :=
  s^2 • (a + L v) + (s^2)^2 • (b + M v)

theorem scaled_fixed_point (G : A → V) (hG : AnalyticAt ℝ G 0)
    (a b : A) (L M : V →L[ℝ] A) {O : Set A} (hO : O ∈ 𝓝 (0:A)) :
    ∃ s : ℝ, 0 < s ∧ ∃ v : V, scaledArgs a b L M s v ∈ O ∧ v = G (scaledArgs a b L M s v) := by
  let c := G 0
  let q : ℝ × V := (0,c)
  let args := fun p : ℝ × V => scaledArgs a b L M p.1 p.2
  have aq : args q = 0 := by simp [args,q,scaledArgs]
  have fstD := hasStrictFDerivAt_fst (𝕜:=ℝ) (p:=q)
  have sndD := hasStrictFDerivAt_snd (𝕜:=ℝ) (p:=q)
  have sqD : HasStrictFDerivAt (𝕜:=ℝ) (fun p : ℝ × V => p.1^2) 0 q := by
    simpa [pow_two,q] using fstD.mul fstD
  have fourD : HasStrictFDerivAt (𝕜:=ℝ) (fun p : ℝ × V => (p.1^2)^2) 0 q := by
    simpa [pow_two,q] using sqD.mul sqD
  have AD : HasStrictFDerivAt (𝕜:=ℝ) args 0 q := by
    have da := (hasStrictFDerivAt_const (𝕜:=ℝ) a q).add (L.hasStrictFDerivAt.comp q sndD)
    have db := (hasStrictFDerivAt_const (𝕜:=ℝ) b q).add (M.hasStrictFDerivAt.comp q sndD)
    have z (v : A) : (0 : (ℝ × V) →L[ℝ] ℝ).smulRight v = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      exact zero_smul ℝ v
    simpa [args,scaledArgs,q,z] using (sqD.smul da).add (fourD.smul db)
  have gc : AnalyticAt ℝ G (args q) := aq.symm ▸ hG
  have gD : HasStrictFDerivAt (𝕜:=ℝ) (fun p => G (args p)) 0 q := by
    simpa using ((gc.contDiffAt (n:=1)).hasStrictFDerivAt le_rfl).comp q AD
  let H (p : ℝ × V) := p - ((0:ℝ),G (args p))
  have hd : HasStrictFDerivAt H ((ContinuousLinearEquiv.refl ℝ (ℝ × V) : (ℝ × V) →L[ℝ] (ℝ × V))) q := by
    have d := (hasStrictFDerivAt_id (𝕜:=ℝ) q).sub ((hasStrictFDerivAt_const (𝕜:=ℝ) (0:ℝ) q).prodMk gD)
    convert d using 1
    ext p <;> simp
  have imageN : H '' (args ⁻¹' O) ∈ 𝓝 (H q) := by
    rw [← hd.map_nhds_eq_of_equiv]
    exact image_mem_map (AD.continuousAt.preimage_mem_nhds (aq.symm ▸ hO))
  have hq : H q = 0 := by simp [H,aq,q,c]
  rw [hq] at imageN
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp imageN
  have hs : (r/2,(0:V)) ∈ Metric.ball (0:ℝ × V) r := by
    simp [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hr,hr,half_lt_self hr]
  obtain ⟨p,hp,eq⟩ := inside hs
  have first : p.1 = r/2 := by simpa [H] using congrArg Prod.fst eq
  have second : p.2 = G (args p) := sub_eq_zero.mp (congrArg Prod.snd eq)
  exact ⟨p.1,first ▸ half_pos hr,p.2,hp,second⟩

end
end Conformal49.CKSeries
