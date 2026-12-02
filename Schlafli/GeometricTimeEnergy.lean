import Schlafli.GeometricSymbolEnergy


namespace Schlafli.GeometricTimeEnergy
noncomputable section
open Set MeasureTheory TorusCoefficientDecay CutoffCommutator GeometricSymbolEnergy
open FiniteHilbertEnergy FrequencyGain GalerkinCoercivity SpatialAdjoint ThreeMovingPencil ThreeMovingGeometry
open scoped Interval
abbrev Segment := Icc (0:ℝ) 1
abbrev BoxField := C(Segment × Segment,ℂ)
def sample (f : BoxField) (x y : ℝ) :=
  f (projIcc 0 1 (by norm_num) x, projIcc 0 1 (by norm_num) y)

private theorem waveC (n : ℤ) : Continuous (wave n) :=
  (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)

private theorem sliceC (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (k : ℤ) :
    Continuous (fun x => coeff (f x) k) := by
  simp only [coeff_integral]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((waveC _).comp continuous_snd).mul hf

private theorem addC (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) (k : ℤ) :
    coeff (fun x => u x+v x) k = coeff u k + coeff v k := by
  simp only [coeff_integral,mul_add]
  exact intervalIntegral.integral_add (((waveC _).mul hu).intervalIntegrable 0 1)
    (((waveC _).mul hv).intervalIntegrable 0 1)

private theorem mulC (u : ℝ → ℂ) (c : ℝ) (k : ℤ) :
    coeff (fun x => c • u x) k = c • coeff u k := by
  simp only [coeff_integral,mul_smul_comm,intervalIntegral.integral_smul]

private theorem sample_cont (f : BoxField) : Continuous (sample f).uncurry :=
  f.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

/-- The very same double integral defining physical fourth-order Fourier
decay is a continuous linear functional on the compact spatial square. -/
def boxCoeff (a : Freq) : BoxField →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeff₂ (sample f) a.1 a.2
      map_add' := by
        intro f g
        let F := sample f
        let G := sample g
        have e (x : ℝ) := addC (F x) (G x)
          ((sample_cont f).comp (continuous_const.prodMk continuous_id))
          ((sample_cont g).comp (continuous_const.prodMk continuous_id)) a.2
        change coeff (fun x => coeff (fun y => F x y+G x y) a.2) a.1 = _
        simp_rw [e]
        exact addC _ _ (sliceC F (sample_cont f) a.2) (sliceC G (sample_cont g) a.2) _
      map_smul' := by
        intro c v
        change coeff (fun x => coeff (fun y => c • sample v x y) a.2) a.1 = _
        simp only [mulC]; rfl } 1 (by
          intro f
          change ‖coeff (fun x => coeff (sample f x) a.2) a.1‖ ≤ 1*‖f‖
          rw [one_mul]
          exact coeff_bound (fun x _ => coeff_bound (fun y _ => f.norm_coe_le_norm _) a.2) a.1)

def onSquare (f : ℝ → ℝ → ℂ) (hc : Continuous f.uncurry) : BoxField :=
  ⟨fun v => f v.1 v.2, hc.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩

theorem box_eq (f : ℝ → ℝ → ℂ) (hf : Continuous f.uncurry) (k : Freq) :
    boxCoeff k (onSquare f hf) = coeff₂ f k.1 k.2 := by
  change coeff (fun x => coeff (sample (onSquare f hf) x) k.2) k.1 = _
  rw [coeff₂,coeff_integral,coeff_integral]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
  dsimp only
  congr 1
  rw [coeff_integral,coeff_integral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hy
  simp only [sample,onSquare,projIcc_of_mem (by norm_num : (0:ℝ)≤1) hx,
    projIcc_of_mem (by norm_num : (0:ℝ)≤1) hy,ContinuousMap.coe_mk]

theorem coeff_time {I : Set ℝ} {t : ℝ} (f : ℝ → ℝ → ℝ → ℂ) (g : ℝ → ℝ → ℂ)
    (hf : ∀ r, Continuous (f r).uncurry) (hg : Continuous g.uncurry)
    (dh : HasDerivWithinAt (fun r => onSquare (f r) (hf r)) (onSquare g hg) I t) (a : Freq) :
    HasDerivWithinAt (fun r => coeff₂ (f r) a.1 a.2) (coeff₂ g a.1 a.2) I t := by
  have h := (boxCoeff a).hasFDerivAt.comp_hasDerivWithinAt t dh
  simpa only [Function.comp_def,box_eq] using h

variable {ι : Type*} [Fintype ι]

theorem symbol_time {I : Set ℝ} {t : ℝ} (B : ι → Hilbert →L[ℂ] Hilbert)
    (f : ℝ → ι → Direction → ℝ → ℝ → ℂ) (g : ι → Direction → ℝ → ℝ → ℂ) (d : Direction)
    (hf : ∀ r i, Continuous (f r i d).uncurry) (hg : ∀ i, Continuous (g i d).uncurry)
    (dh : ∀ i, HasDerivWithinAt (fun r => onSquare (f r i d) (hf r i)) (onSquare (g i d) (hg i)) I t)
    (a : Freq) :
    HasDerivWithinAt (fun r => symbolCoeff B (f r) a d) (symbolCoeff B g a d) I t := by
  apply HasDerivWithinAt.sum
  intro i _
  exact (coeff_time (fun r => f r i d) (g i d) (fun r => hf r i) (hg i) (dh i) a).smul_const (B i)

theorem sym_time {I : Set ℝ} {t : ℝ} (base : Freq → SpatialAdjoint.Operator)
    (F : ℝ → Kernel Hilbert) (D : Kernel Hilbert)
    (h : ∀ d k, HasDerivWithinAt (fun r => F r d k) (D d k) I t) (m k : Freq) :
    HasDerivWithinAt (fun r => (symKernel base (F r) m k).restrictScalars ℝ)
      ((symCell D m k).restrictScalars ℝ) I t := by
  let adj : SpatialAdjoint.Operator →L[ℝ] SpatialAdjoint.Operator :=
    (starL' ℝ).toContinuousLinearMap
  have hd : HasDerivWithinAt (fun r => ContinuousLinearMap.adjoint (F r (k-m) m))
      (ContinuousLinearMap.adjoint (D (k-m) m)) I t :=
    adj.hasFDerivAt.comp_hasDerivWithinAt t (h (k-m) m)
  have ds : HasDerivWithinAt (fun r => symCell (F r) m k) (symCell D m k) I t :=
    ((h (m-k) k).add hd).const_smul ((2:ℂ)⁻¹)
  have dt := ds.const_add (if k=m then base m else 0)
  exact (ContinuousLinearMap.restrictScalarsL ℂ Hilbert Hilbert ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t dt

/-- The derivative of the geometric Fourier energy is controlled entirely by
a physical time derivative in the uniform norm and four pure spatial derivatives.
The resulting constant is common to all Galerkin windows. -/
theorem field_time {I : Set ℝ} {t : ℝ} (z : Jet) (w : Freq → Transverse)
    (B : ι → Hilbert →L[ℂ] Hilbert) (f : ℝ → ι → Direction → ℝ → ℝ → ℂ)
    (g : ι → Direction → ℝ → ℝ → ℂ) (C : ι → ℝ) (hc : ∀ i, 0 ≤ C i)
    (hf : ∀ r i k, Continuous (f r i (w k)).uncurry)
    (hg : ∀ i k, PeriodicFour (g i (w k)) (C i))
    (dh : ∀ i k, HasDerivWithinAt (fun r => onSquare (f r i (w k)) (hf r i k))
      (onSquare (g i (w k)) (hg i k).reg.continuous) I t) :
    let D := symCell (fun a k => symbolCoeff B g a (w k))
    (∀ m k, HasDerivWithinAt (fun r => (geometricField z w B (f r) m k).restrictScalars ℝ)
      ((D m k).restrictScalars ℝ) I t) ∧
    ∀ W u, quadratic W u (applyK W D u) ≤ ((∑ i, C i*‖B i‖)*radius4)*mass W u := by
  constructor
  · intro m k
    apply sym_time
    intro a q
    exact symbol_time B f g (w q) (fun r i => hf r i q) (fun i => (hg i q).reg.continuous)
      (fun i => dh i q) a
  · intro W u
    apply sym_time_bound W _ (Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (norm_nonneg _)))
    intro m _ k _
    apply sym_decay
    exact fun a j => symbolCoeff_decay B g C a (w j) (fun i => hg i j)

#print axioms field_time
#print axioms coeff_time
end
end Schlafli.GeometricTimeEnergy