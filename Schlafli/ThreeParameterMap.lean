import Schlafli.ParameterBlowup
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

namespace Schlafli.ThreeParameterMap
open ThreePolynomialSeed ParameterBlowup
noncomputable section
abbrev Normal := Fin 2 → ℝ
abbrev Target := Fin 5 → ℝ
def join {A : Type*} (u : Fin 3 → A) (v : Fin 2 → A) (i : Fin 5) : A :=
  match i.val with
  | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => v 0 | _ => v 1
def map5 (s : ℝ) (U : Vec → Vec) (V : Vec → Normal) (x : Vec) : Target :=
  join (x+s • U x) (Real.sqrt s • V x)

private theorem join_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {u : E → Vec} {v : E → Normal} {du : E →L[ℝ] Vec} {dv : E →L[ℝ] Normal}
    (hu : HasFDerivAt u du x) (hv : HasFDerivAt v dv x) (z : E) :
    fderiv ℝ (fun y => join (u y) (v y)) x z = join (du z) (dv z) := by
  let L := join (fun i => (ContinuousLinearMap.proj (R:=ℝ) i).comp du)
                (fun i => (ContinuousLinearMap.proj (R:=ℝ) i).comp dv)
  have h : HasFDerivAt (fun y => join (u y) (v y)) (ContinuousLinearMap.pi L) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    have h₁ (j : Fin 3) := (hasFDerivAt_apply (𝕜:=ℝ) j (u x)).comp x hu
    have h₂ (j : Fin 2) := (hasFDerivAt_apply (𝕜:=ℝ) j (v x)).comp x hv
    fin_cases i
    · exact h₁ 0
    · exact h₁ 1
    · exact h₁ 2
    · exact h₂ 0
    · exact h₂ 1
  rw [h.fderiv]
  funext i; fin_cases i <;> rfl

theorem map5_fderiv (s : ℝ) {U : Vec → Vec} {V : Vec → Normal} {x : Vec}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) (z : Vec) :
    fderiv ℝ (map5 s U V) x z =
      join (z+s • fderiv ℝ U x z) (Real.sqrt s • fderiv ℝ V x z) :=
  join_derivative ((hasFDerivAt_id (𝕜:=ℝ) x).add (hU.hasFDerivAt.const_smul s))
    (hV.hasFDerivAt.const_smul (Real.sqrt s)) z

theorem map5_smooth {n : WithTop ℕ∞} (s : ℝ) {U : Vec → Vec} {V : Vec → Normal}
    (hU : ContDiff ℝ n U) (hV : ContDiff ℝ n V) : ContDiff ℝ n (map5 s U V) := by
  have pu (j : Fin 3) := (contDiff_apply (𝕜:=ℝ) (E:=ℝ) (n:=n) j).comp
    (contDiff_id.add (hU.const_smul s))
  have pv (j : Fin 2) := (contDiff_apply (𝕜:=ℝ) (E:=ℝ) (n:=n) j).comp
    (hV.const_smul (Real.sqrt s))
  apply contDiff_pi.mpr
  intro i; fin_cases i
  · exact pu 0
  · exact pu 1
  · exact pu 2
  · exact pv 0
  · exact pv 1

private theorem paired_join (u h : Vec) (v k : Normal) :
    (∑ i,join u v i * join h k i) = dot u h + v 0*k 0 + v 1*k 1 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change u 0*h 0+(u 1*h 1+(u 2*h 2+(v 0*k 0+v 1*k 1))) = _
  unfold dot; ring

def reducedMap (s : ℝ) (U : Vec → Vec) (V : Vec → Normal) (w : Vec → ℝ)
    (x z z' : Vec) : ℝ :=
  reduced s (w x) z z' (fderiv ℝ U x z) (fderiv ℝ U x z')
    (fderiv ℝ V x z 0) (fderiv ℝ V x z 1) (fderiv ℝ V x z' 0) (fderiv ℝ V x z' 1)
def inducedGram (F : Vec → Target) (x v z : Vec) : ℝ :=
  ∑ i,fderiv ℝ F x v i * fderiv ℝ F x z i

theorem actual_gram {s : ℝ} (hs : 0 ≤ s) {U : Vec → Vec} {V : Vec → Normal}
    (w : Vec → ℝ) {x : Vec} (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (z z' : Vec) :
    (1+s*w x)*inducedGram (map5 s U V) x z z' = dot z z'+s*reducedMap s U V w x z z' := by
  simp only [inducedGram,map5_fderiv s hU hV,paired_join]
  exact gram_exact hs _ _ _ _ _ _ _ _ _

/-- In the convention Gram = positive scalar times the prescribed bilinear form. -/
theorem conformal_factor {s : ℝ} (hs : 0 ≤ s) {U : Vec → Vec} {V : Vec → Normal}
    (w : Vec → ℝ) {x : Vec} (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hw : 0 < 1+s*w x) :
    0 < (1+s*w x)⁻¹ ∧ ∀ z z',
      inducedGram (map5 s U V) x z z' = (1+s*w x)⁻¹*(dot z z'+s*reducedMap s U V w x z z') := by
  refine ⟨inv_pos.mpr hw,fun z z' => ?_⟩
  rw [← actual_gram hs w hU hV z z',← mul_assoc, inv_mul_cancel₀ hw.ne',one_mul]

open ThreeReferenceData

def seedForm (j : Fin 2) : ZForm := if j.val=0 then first else second
def seedNormal (x : Vec) (j : Fin 2) : ℝ := normal (seedForm j) x

local macro "polynomial_smooth" : tactic => `(tactic|
  repeat' first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | apply ContDiff.add |
    apply ContDiff.sub | apply ContDiff.neg | apply ContDiff.mul)

theorem cubic_smooth {n : WithTop ℕ∞} : ContDiff ℝ n cubic := by
  apply contDiff_pi.mpr; intro j
  simp only [cubic,tri,dot,act,div_eq_mul_inv]
  polynomial_smooth

theorem normal_smooth {n : WithTop ℕ∞} : ContDiff ℝ n seedNormal := by
  apply contDiff_pi.mpr; intro j
  simp only [seedNormal,normal,quad,dot,act,div_eq_mul_inv]
  polynomial_smooth

private theorem line_derivative (x z : Vec) : HasDerivAt (line x z) z 0 := by
  apply hasDerivAt_pi.mpr; intro j
  simpa [line] using (hasDerivAt_const (0:ℝ) (x j)).add ((hasDerivAt_id (0:ℝ)).mul_const (z j))
private theorem line_at_zero (x z : Vec) : x=line x z 0 := by funext i; simp [line]

theorem seed_fderiv (x z : Vec) :
    fderiv ℝ cubic x z = dcubic x z ∧
    fderiv ℝ seedNormal x z = fun j => cross (seedForm j) x z / 2 := by
  have hu := (cubic_smooth (n:=1)).differentiable (by decide : (1:WithTop ℕ∞) ≤ 1)
  have hv := (normal_smooth (n:=1)).differentiable (by decide : (1:WithTop ℕ∞) ≤ 1)
  constructor
  · have d := (hu x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative x z) (line_at_zero x z)
    exact d.unique (hasDerivAt_pi.mpr (fun j => seed_cubic_derivative x z j))
  · have d := (hv x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative x z) (line_at_zero x z)
    exact d.unique (hasDerivAt_pi.mpr (fun j => normal_deriv (seedForm j) x z))

theorem actual_seed_zero (x z z' : Vec) :
    reducedMap 0 cubic seedNormal (quad schouten) x z z' = 0 := by
  simp only [reducedMap,(seed_fderiv x z).1,(seed_fderiv x z).2,
    (seed_fderiv x z').1,(seed_fderiv x z').2]
  exact base_zero x z z'

#print axioms map5_smooth
#print axioms actual_gram
#print axioms conformal_factor
#print axioms actual_seed_zero
end
end Schlafli.ThreeParameterMap
