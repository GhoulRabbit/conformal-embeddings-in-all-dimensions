import Schlafli.FourierCoupling
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Schlafli.PrincipalBridge
open FourierCoupling MeasureTheory
noncomputable section
abbrev Torus := AddCircle (1:ℝ) × AddCircle (1:ℝ)
def haar : Measure Torus :=
  (AddCircle.haarAddCircle (T:=1)).prod (AddCircle.haarAddCircle (T:=1))
instance : IsProbabilityMeasure haar := by unfold haar; infer_instance
def wave (a : Freq) (x : Torus) : ℂ := fourier a.1 x.1 * fourier a.2 x.2
private theorem wave_cont (a : Freq) : Continuous (wave a) :=
  ((fourier a.1).continuous.comp continuous_fst).mul ((fourier a.2).continuous.comp continuous_snd)
private theorem wave_norm (a : Freq) (x : Torus) : ‖wave a x‖ = 1 := by
  unfold wave
  rw [norm_mul]
  simp only [show ‖fourier a.1 x.1‖=1 from Circle.norm_coe _,
    show ‖fourier a.2 x.2‖=1 from Circle.norm_coe _,one_mul]
private theorem wave_shift (d b : Freq) (x : Torus) :
    wave (-(d-b)) x=wave (-d) x*wave b x := by
  rw [show -(d-b) = -d+b by abel]
  simp only [wave,Prod.fst_add,Prod.snd_add,fourier_add]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
def coeff (h : Torus → Op E) (d : Freq) : Op E := ∫ x, wave (-d) x • h x ∂haar

def leftOp (B : Op E) : Op E →L[ℂ] Op E := ContinuousLinearMap.compL ℂ E E E B
def rightOp (B : Op E) : Op E →L[ℂ] Op E := (ContinuousLinearMap.compL ℂ E E E).flip B
def interaction (A : Channel → Op E) (c : Channel) (k : Freq) : Op E →L[ℂ] Op E :=
  freq c.1 k • (rightOp (A c)-leftOp (adjCoeff A c))

private theorem interaction_apply (A : Channel → Op E) (c : Channel) (k : Freq) (B : Op E) :
    interaction A c k B = freq c.1 k • (B.comp (A c) - (adjCoeff A c).comp B) := rfl

def mode (A : Channel → Op E) (c : Channel) (k : Freq) (x : Torus) :=
  freq c.1 k • (wave c.2 x • A c)
def starMode (A : Channel → Op E) (c : Channel) (k : Freq) (x : Torus) :=
  freq c.1 k • (wave c.2 x • adjCoeff A c)

private def flipChannel : Channel ≃ Channel := (Equiv.refl (Fin 2)).prodCongr (Equiv.neg Freq)

private theorem adjoint_series (A : Channel → Op E) (k : Freq) (x : Torus) {B : Op E}
    (expansion : HasSum (fun c => mode A c k x) B) :
    HasSum (fun c => starMode A c k x) (ContinuousLinearMap.adjoint B) := by
  have a := expansion.map ContinuousLinearMap.adjoint ContinuousLinearMap.adjoint.continuous
  have r := flipChannel.hasSum_iff.mpr a
  have eqf : (fun c : Channel => ContinuousLinearMap.adjoint (mode A (flipChannel c) k x)) =
      (fun c => starMode A c k x) := by
    funext c
    obtain ⟨j,b⟩ := c
    change ContinuousLinearMap.adjoint (freq j k • (wave (-b) x • A (j,-b))) =
      freq j k • (wave b x • ContinuousLinearMap.adjoint (A (j,-b)))
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ), map_smulₛₗ, Complex.conj_ofReal]
    simp [wave, fourier_neg]
  rw [←eqf]
  exact r

private theorem mode_commutator (A : Channel → Op E) (c : Channel) (k : Freq)
    (x : Torus) (B : Op E) :
    leftOp B (mode A c k x)-rightOp B (starMode A c k x) =
    wave c.2 x • interaction A c k B := by
  change B.comp (freq c.1 k • (wave c.2 x • A c))-
    (freq c.1 k • (wave c.2 x • adjCoeff A c)).comp B = _
  simp only [interaction_apply,ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,smul_sub]
  rw [smul_comm (freq c.1 k) (wave c.2 x),smul_comm (freq c.1 k) (wave c.2 x)]

private theorem principal_integral (A : Channel → Op E) (h : Torus → Op E) (hc : Continuous h)
    (k m : Freq) (c : Channel) :
    ∫ x, wave (-(m-k)) x • (wave c.2 x • interaction A c k (h x)) ∂haar =
      freq c.1 k • ((coeff h (m-k-c.2)).comp (A c) - (adjCoeff A c).comp (coeff h (m-k-c.2))) := by
  let T := interaction A c k
  have hh : Continuous (fun x => wave (-(m-k-c.2)) x • h x) := (wave_cont _).smul hc
  have hi : Integrable (fun x => wave (-(m-k-c.2)) x • h x) haar :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, T (wave (-(m-k-c.2)) x • h x) ∂haar := by
      congr 1
      funext x
      rw [T.map_smul,wave_shift (m-k) c.2 x, mul_smul]
    _ = _ := T.integral_comp_comm hi

/-- H is the actual Fourier integral of the continuous symbol on T².
The two absolutely converging fields are the Fourier series of the pencil
and of its adjoint; their total products are compared pointwise. -/
theorem principal_hasSum_zero (A : Channel → Op E) (h : Freq → Torus → Op E)
    (k m : Freq) (hc : Continuous (h k)) (pencil : Torus → Op E)
    (expand : ∀ x, HasSum (fun c => mode A c k x) (pencil x))
    (symm : ∀ x, (h k x).comp (pencil x) = (ContinuousLinearMap.adjoint (pencil x)).comp (h k x))
    (mass : Summable (fun c => ‖interaction A c k‖)) :
    HasSum (fun c => principal A (fun a n => coeff (h n) a) c m k) 0 := by
  let M := ‖(⟨h k,hc⟩ : C(Torus,Op E))‖
  have point (x : Torus) : HasSum
      (fun c => wave c.2 x • interaction A c k (h k x)) 0 := by
    have l := (leftOp (h k x)).hasSum (expand x)
    have r := (rightOp (h k x)).hasSum (adjoint_series A k x (expand x))
    have eq : leftOp (h k x) (pencil x)-rightOp (h k x) (ContinuousLinearMap.adjoint (pencil x))=0 :=
      sub_eq_zero.mpr (symm x)
    simpa only [mode_commutator,eq] using l.sub r
  let F (c : Channel) (x : Torus) := wave (-(m-k)) x • (wave c.2 x • interaction A c k (h k x))
  have D : HasSum (fun c => ∫ x, F c x ∂haar) (∫ _x : Torus, (0:Op E) ∂haar) := by
    apply hasSum_integral_of_dominated_convergence (fun c _ => ‖interaction A c k‖*M)
    · intro c
      exact ((wave_cont _).smul ((wave_cont _).smul ((interaction A c k).continuous.comp hc))).aestronglyMeasurable
    · intro c
      apply Filter.Eventually.of_forall
      intro x
      change ‖wave (-(m-k)) x • (wave c.2 x • interaction A c k (h k x))‖ ≤ _
      rw [norm_smul (wave (-(m-k)) x) (wave c.2 x • interaction A c k (h k x)),
        norm_smul (wave c.2 x) (interaction A c k (h k x)),wave_norm,wave_norm,one_mul,one_mul]
      exact ((interaction A c k).le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (⟨h k,hc⟩ : C(Torus,Op E)) x) (norm_nonneg _)
    · exact Filter.Eventually.of_forall (fun _ => mass.mul_right _)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall (fun x => by simpa [F] using (point x).const_smul (wave (-(m-k)) x))
  simpa only [F,principal_integral A (h k) hc,integral_zero,principal] using D

/-- The final Schur bound now takes the actual spatial symmetrization law.
Every coefficient of H in this statement is the normalized double Fourier integral. -/
theorem coupled_from_spatial_symmetry (A : Channel → Op E) (h : Freq → Torus → Op E)
    (pencil : Freq → Torus → Op E) {v : Freq → ℝ}
    (hv : Bounds (fun a n => coeff (h n) a) v) (vs : Summable v) (asum : Summable (mass A))
    (S T : Finset Freq) (hc : ∀ k ∈ S, Continuous (h k))
    (expand : ∀ k ∈ S, ∀ x, HasSum (fun c => mode A c k x) (pencil k x))
    (symm : ∀ k ∈ S, ∀ x, (h k x).comp (pencil k x) =
      (ContinuousLinearMap.adjoint (pencil k x)).comp (h k x))
    (am : ∀ k ∈ S, Summable (fun c => ‖interaction A c k‖)) (u : Freq → E) :
    ∑ m ∈ T, ‖∑ k ∈ S, fullKernel A (fun a n => coeff (h n) a) m k (u k)‖^2 ≤
      ((∑' c, mass A c)*(∑' d, v d))^2 * ∑ k ∈ S, ‖u k‖^2 :=
  infinite_coupled_l2 A _ hv vs asum S T
    (fun m _ k hk => principal_hasSum_zero A h k m (hc k hk) (pencil k) (expand k hk)
      (symm k hk) (am k hk)) u

#print axioms principal_hasSum_zero
#print axioms coupled_from_spatial_symmetry
end
end Schlafli.PrincipalBridge
