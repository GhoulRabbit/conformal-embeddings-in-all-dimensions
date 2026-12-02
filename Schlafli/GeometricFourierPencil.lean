import Schlafli.PhysicalCoefficientBridge
import Schlafli.GeometricSymbolEnergy
import Mathlib.Analysis.Normed.Module.Dual

namespace Schlafli.GeometricFourierPencil
open PhysicalCoefficientBridge UnitAddTorus MeasureTheory FourierCoupling PrincipalBridge
open ThreeMovingPencil ThreeMovingGeometry SpatialAdjoint
noncomputable section

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem vector_inversion {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (f : C(PhysicalGalerkin.Space,V)) (absum : Summable (fun k => ‖mFourierCoeff f k‖))
    (x : PhysicalGalerkin.Space) :
    HasSum (fun k => mFourier k x • mFourierCoeff f k) (f x) := by
  let term := fun k => mFourier k x • mFourierCoeff f k
  have sm : Summable term := Summable.of_norm_bounded _ absum (fun k => by
    simp [term, norm_smul,mFourier,Fin.prod_univ_two, Circle.norm_coe])
  convert sm.hasSum using 1
  apply (NormedSpace.eq_iff_forall_dual_eq ℂ).2
  intro l
  let g : C(PhysicalGalerkin.Space,ℂ) := ⟨fun y => l (f y), l.continuous.comp f.continuous⟩
  have cf (k : PhysicalGalerkin.Mode) : mFourierCoeff g k = l (mFourierCoeff f k) := by
    have hi : Integrable (fun y => mFourier (-k) y • f y) :=
      ((mFourier (-k)).continuous.smul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa only [g,mFourierCoeff,map_smul,ContinuousMap.coe_mk] using l.integral_comp_comm hi
  have gsum : Summable (mFourierCoeff g) := by
    apply Summable.of_norm_bounded _ (absum.mul_left ‖l‖)
    intro k
    rw [cf]
    exact l.le_opNorm _
  have gseries := hasSum_mFourier_series_apply_of_summable gsum x
  have lseries := l.hasSum sm.hasSum
  have equal : (fun k => l (term k)) = (fun k => mFourierCoeff g k • mFourier k x) := by
    funext k
    simp [term,cf,smul_eq_mul,mul_comm]
  rw [equal] at lseries
  exact gseries.unique lseries

theorem operator_inversion (f : Torus → Operator) (hf : Continuous f)
    (hs : Summable (fun k => ‖coeff f k‖)) (x : Torus) :
    HasSum (fun k => wave k x • coeff f k) (f x) := by
  let g : C(PhysicalGalerkin.Space,Operator) := ⟨f ∘ spaceEquiv,
    hf.comp (Homeomorph.finTwoArrow (X:=UnitAddCircle)).continuous⟩
  have h (k : PhysicalGalerkin.Mode) : mFourierCoeff g k = coeff f (frequencyEquiv k) :=
    operator_coefficient f k
  have gs : Summable (fun k => ‖mFourierCoeff g k‖) := by
    simp_rw [h]
    exact hs.comp_injective frequencyEquiv.injective
  have hi := vector_inversion g gs (spaceEquiv.symm x)
  apply frequencyEquiv.hasSum_iff.mp
  simp_rw [h, wave_eq, spaceEquiv.apply_symm_apply] at hi
  simpa only [g, ContinuousMap.coe_mk, Function.comp_apply, spaceEquiv.apply_symm_apply] using hi


theorem real_action (t : ℝ) (Q : Operator) : t • Q = (t:ℂ) • Q := by ext u i; rfl

theorem two_series (F : Fin 2 → Torus → Operator) (hf : ∀ j, Continuous (F j))
    (hs : ∀ j, Summable (fun b => ‖coeff (F j) b‖)) (k : Freq) (x : Torus) :
    HasSum (fun c => mode (fun c => coeff (F c.1) c.2) c k x)
      (∑ j : Fin 2, freq j k • F j x) := by
  let a := fun (c : Channel) => mode (fun c => coeff (F c.1) c.2) c k x
  have fibers (j : Fin 2) : HasSum (fun b => a (j,b)) (freq j k • F j x) := by
    change HasSum (fun b => freq j k • (wave b x • coeff (F j) b)) (freq j k • F j x)
    exact (operator_inversion (F j) (hf j) (hs j) x).const_smul (freq j k)
  have sm : Summable a := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun c => norm_nonneg (a c))).2
    refine ⟨fun j => ?_, (hasSum_fintype _).summable⟩
    apply ((hs j).mul_left |freq j k|).congr
    intro b
    change _ = ‖freq j k • (wave b x • coeff (F j) b)‖
    have hn (z : ℂ) (Q : Operator) : ‖z • Q‖ = ‖z‖ * ‖Q‖ := norm_smul z Q
    rw [real_action, hn, hn]
    have hw : ‖wave b x‖=1 := by
      unfold wave
      rw [norm_mul]
      simp only [show ‖fourier b.1 x.1‖=1 from Circle.norm_coe _,
        show ‖fourier b.2 x.2‖=1 from Circle.norm_coe _,one_mul]
    rw [hw,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply sm.hasSum_iff.mpr
  rw [sm.tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (fibers j).tsum_eq

/-- The true transverse length includes the third component of the covector
(p,q,-p-q). At frequency zero an arbitrary fixed unit covector is admissible. -/
def radius (w : Transverse) := Real.sqrt (ThreeSymbol.lengthSq w.1 w.2)
def direction (w : Transverse) : Transverse :=
  if w=0 then ((Real.sqrt 2)⁻¹,0) else (radius w)⁻¹ • w

private theorem radius_sq (w : Transverse) : (radius w)^2=ThreeSymbol.lengthSq w.1 w.2 :=
  Real.sq_sqrt (by unfold ThreeSymbol.lengthSq; positivity)

private theorem radius_pos {w : Transverse} (hw : w ≠ 0) : 0 < radius w := by
  apply Real.sqrt_pos_of_pos
  unfold ThreeSymbol.lengthSq
  by_contra! h
  have ha : w.1=0 := by nlinarith only [h,sq_nonneg w.1,sq_nonneg w.2,sq_nonneg (-w.1-w.2)]
  have hb : w.2=0 := by nlinarith only [h,sq_nonneg w.1,sq_nonneg w.2,sq_nonneg (-w.1-w.2)]
  exact hw (Prod.ext ha hb)

theorem unit_direction (w : Transverse) : direction w ∈ directions := by
  change ThreeSymbol.lengthSq (direction w).1 (direction w).2 = 1
  by_cases h : w=0
  · simp only [direction,h,if_true,ThreeSymbol.lengthSq,sub_zero,zero_pow,add_zero,even_two.neg_pow]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
  · have hn := (radius_pos h).ne'
    simp only [direction,if_neg h,ThreeSymbol.lengthSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    have e := radius_sq w
    unfold ThreeSymbol.lengthSq at e
    nlinarith

theorem frequency_direction (w : Transverse) : (radius w) • (direction w) = w := by
  by_cases hw : w=0
  · subst w
    simp [radius, ThreeSymbol.lengthSq]
  · simp [direction,hw,smul_smul,(radius_pos hw).ne']

def combined (A : Fin 2 → ThreePolynomialEnergy.Mat) (p : Transverse) :=
  p.1 • A 0 + p.2 • A 1

private theorem operator_real_linear (A B : ThreePolynomialEnergy.Mat) (a b : ℝ) :
    operator (a • A + b • B) = a • operator A + b • operator B := by
  let T : Matrix I I ℂ →ₗ[ℂ] Operator :=
    ((Matrix.toEuclideanLin (𝕜:=ℂ) (m:=I) (n:=I)).trans LinearMap.toContinuousLinearMap).toLinearMap
  change T (complexMatrix (a • A + b • B)) = a • T (complexMatrix A) + b • T (complexMatrix B)
  have h : complexMatrix (a • A + b • B) =
      (a:ℂ) • complexMatrix A + (b:ℂ) • complexMatrix B := by
    ext i j
    simp [complexMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [h, map_add, map_smul, map_smul]
  rfl

def coefficientField (A : Fin 2 → Torus → ThreePolynomialEnergy.Mat) (j : Fin 2) (x : Torus) :=
  operator (A j x)

def energyField (A : Fin 2 → Torus → ThreePolynomialEnergy.Mat) (k : Freq) (x : Torus) :=
  operator (gram (combined (fun j => A j x) (direction (CutoffCommutator.coord k))))

theorem physical_symmetry (A : Fin 2 → Torus → ThreePolynomialEnergy.Mat) (k : Freq) (x : Torus) :
    let p := ∑ j : Fin 2, freq j k • coefficientField A j x
    (energyField A k x).comp p = (ContinuousLinearMap.adjoint p).comp (energyField A k x) := by
  let w := CutoffCommutator.coord k
  let d := direction w
  let M := combined (fun j => A j x) d
  let r := radius w
  have eq : (∑ j : Fin 2, freq j k • coefficientField A j x) =
      operator (r • M) := by
    have h : r • d = w := frequency_direction w
    have h0 : r*d.1=w.1 := congrArg Prod.fst h
    have h1 : r*d.2=w.2 := congrArg Prod.snd h
    dsimp only [M,combined]
    rw [smul_add,smul_smul,smul_smul,h0,h1,operator_real_linear,Fin.sum_univ_two]
    simp [coefficientField, freq, w, CutoffCommutator.coord]
  have opScale : operator (r • M) = r • operator M := by
    have zz : (0:ℝ) • operator 0 = 0 := by
      ext u i
      simp only [ContinuousLinearMap.smul_apply,PiLp.smul_apply,Complex.real_smul,
        Complex.ofReal_zero,zero_smul,ContinuousLinearMap.zero_apply,PiLp.zero_apply]
    simpa only [zero_smul, add_zero,zz] using operator_real_linear M 0 r 0
  dsimp only
  rw [eq,opScale]
  change (operator (gram M)).comp (r • operator M) =
    (ContinuousLinearMap.adjoint (r • operator M)).comp (operator (gram M))
  have hr : r • operator M = (r:ℂ) • operator M := by ext u i; rfl
  rw [hr,map_smulₛₗ,Complex.conj_ofReal,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,complex_symmetrizes]



#print axioms two_series
#print axioms unit_direction
#print axioms physical_symmetry
end
end Schlafli.GeometricFourierPencil
