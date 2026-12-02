import Schlafli.SpatialJetCalculus

namespace Schlafli.SpatialJetGradient
open PhysicalGalerkin SpatialJetCalculus SmoothGalerkinLimit SmoothGalerkinLimitPDE
open DifferentiatedGalerkinData Set MeasureTheory
open scoped Topology Interval
noncomputable section

def dx (p : ℝ×ℝ) := point p.1 p.2

theorem dx_cont : Continuous dx := by
  apply continuous_pi; intro j
  fin_cases j
  · exact (AddCircle.continuous_mk' 1).comp continuous_fst
  · exact (AddCircle.continuous_mk' 1).comp continuous_snd

private theorem tx (x y r : ℝ) : shift 0 r + point x y = point (r+x) y := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply]

private theorem ty (x y r : ℝ) : shift 1 r + point x y = point x (r+y) := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply]

private theorem translate_derivative {j : Fin 2} {u v : Field}
    (h : ∀ (x : Space) (t : ℝ), HasDerivAt (fun r => u (shift j r+x)) (v (shift j t+x)) t)
    (r : ℝ) : HasDerivAt (fun s => translate u (shift j s)) (translate v (shift j r)) r := by
  let F := fun s => translate u (shift j s)
  let V := fun s => translate v (shift j s)
  have cv : Continuous V := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact v.continuous.comp ((((continuous_single j).comp (AddCircle.continuous_mk' 1)).comp continuous_fst).add continuous_snd)
  have iden (t : ℝ) : F t = F 0 + ∫ s in (0:ℝ)..t, V s := by
    ext x
    have hi := (ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).intervalIntegral_comp_comm
      (cv.intervalIntegrable (μ:=volume) 0 t)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ Set.uIcc 0 t) => h x s)
      ((((ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).continuous.comp cv)).intervalIntegrable 0 t)
    change F t x = F 0 x + (∫ s in (0:ℝ)..t, V s) x
    rw [show (∫ s in (0:ℝ)..t, V s) x = ∫ s in (0:ℝ)..t, (V s) x from hi.symm]
    change u (shift j t+x) = u (shift j 0+x)+∫ s in (0:ℝ)..t,v (shift j s+x)
    rw [hh]; abel
  change HasDerivAt F (V r) r
  rw [funext iden]
  exact (intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable (μ:=volume) 0 r)
    cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt).const_add _

def grad2 (g₀ g₁ : ℂ) : (ℝ×ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight g₀ +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight g₁).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem gradient {a b : ℝ} (U : Family a b) (hu : Tower U) (s : Word) (t : Time a b) (x : ℝ×ℝ) :
    HasFDerivAt (fun y => U s (t,dx y))
      (grad2 (U (0::s) (t,dx x)) (U (1::s) (t,dx x))) x := by
  let u : Field := (U s).curry t
  let g₀ : Field := (U (0::s)).curry t
  let g₁ : Field := (U (1::s)).curry t
  have ht := translate_derivative (j:=0) (u:=u) (v:=g₀) (fun x r => hu 0 s t x r) x.1
  have right (r : ℝ) : (translate u (shift 0 x.1)) (point 0 r) = u (point x.1 r) := by
    change u (shift 0 x.1+point 0 r)=_
    rw [tx,add_zero]
  have hd := hu 1 s t (point x.1 0) x.2
  simp only [ty,add_zero] at hd
  have byY : HasFDerivAt (fun r => translate u (shift 0 x.1) (point 0 r))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (g₁ (dx x))) x.2 := by
    simp_rw [right]
    exact hd.hasFDerivAt
  have h := MixedSmoothEvolution.joint_derivative (fun r => translate u (shift 0 r))
    (translate g₀ (shift 0 x.1)) (fun r => point 0 r) x.2 x.1 _ ht byY
    ((dx_cont.comp (continuous_const.prodMk continuous_id)).continuousAt)
  have eq (r y : ℝ) (f : Field) : translate f (shift 0 r) (point 0 y) = f (point r y) := by
    change f (shift 0 r+point 0 y)=_; rw [tx,add_zero]
  simp only [eq] at h
  exact h

#print axioms gradient
end
end Schlafli.SpatialJetGradient
