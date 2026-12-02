import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Pointwise linearization of (F,a) ↦ a F*δ with an actual derivative in
    the variation parameter. This supplies the weak solver's source sign. -/
namespace Schlafli.MetricVariation
open scoped InnerProductSpace
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem jet_direction (F V : E → W) (x v : E)
    (hF : DifferentiableAt ℝ F x) (hV : DifferentiableAt ℝ V x) (t : ℝ) :
    fderiv ℝ (fun y => F y + t • V y) x v =
      fderiv ℝ F x v + t • fderiv ℝ V x v := by
  exact congrArg (fun m : E →L[ℝ] W => m v)
    (hF.hasFDerivAt.add (hV.hasFDerivAt.const_smul t)).fderiv

theorem metric_variation (F V : E → W) (x v w : E) (a b : ℝ)
    (hF : DifferentiableAt ℝ F x) (hV : DifferentiableAt ℝ V x) :
    HasDerivAt (fun t : ℝ => (a+t*b) *
      ⟪fderiv ℝ (fun y => F y + t • V y) x v,
        fderiv ℝ (fun y => F y + t • V y) x w⟫_ℝ)
      (b*⟪fderiv ℝ F x v,fderiv ℝ F x w⟫_ℝ +
        a*(⟪fderiv ℝ V x v,fderiv ℝ F x w⟫_ℝ +
           ⟪fderiv ℝ F x v,fderiv ℝ V x w⟫_ℝ)) 0 := by
  simp only [jet_direction F V x _ hF hV]
  have hline (c d : W) : HasDerivAt (fun t : ℝ => c+t • d) d 0 := by
    simpa using HasDerivAt.add (hasDerivAt_const (0 : ℝ) c)
      ((hasDerivAt_id (0 : ℝ)).smul_const d)
  have ha : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa using HasDerivAt.add (hasDerivAt_const (0 : ℝ) a) ((hasDerivAt_id (0 : ℝ)).mul_const b)
  have hinner := (hline (fderiv ℝ F x v) (fderiv ℝ V x v)).inner ℝ
    (hline (fderiv ℝ F x w) (fderiv ℝ V x w))
  convert ha.mul hinner using 1
  simp [real_inner_comm,add_comm,mul_comm]

#print axioms metric_variation
end Schlafli.MetricVariation
