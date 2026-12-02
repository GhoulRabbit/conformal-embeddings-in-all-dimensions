import Schlafli.MetricNormalization
import Schlafli.ConformalTarget
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace Schlafli.CoordinateTransfer
open Matrix MetricNormalization
open scoped Matrix
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev smoothOrder : WithTop ℕ∞ := ↑(⊤ : ℕ∞)

/-- Local realization, with exactly the positivity, topology, and metric
equation in the project's final definition. -/
def LocalSolutionAt (n N : ℕ) (Ω : Set (Vec n)) (p : Vec n)
    (g : Vec n → Mat (Fin n)) : Prop :=
  ∃ (U : Set (Vec n)) (F : Vec n → Vec N) (a : Vec n → ℝ),
    IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ smoothOrder F U ∧
    ContDiffOn ℝ smoothOrder a U ∧ (∀ x ∈ U, 0 < a x) ∧
    Topology.IsEmbedding (fun x : U => F x.val) ∧
    ∀ x ∈ U, ∀ v w : Vec n,
      (∑ i : Fin N, fderiv ℝ F x v i*fderiv ℝ F x w i) =
        a x*(∑ i, ∑ j, g x i j*v i*w j)

def Normalized35 : Prop :=
  ∀ (Ω : Set (Vec 3)) (g : Vec 3 → Mat (Fin 3)),
    IsOpen Ω → 0 ∈ Ω → (∀ i j, ContDiffOn ℝ smoothOrder (fun x => g x i j) Ω) →
      (∀ x ∈ Ω, (g x).PosDef) → g 0=1 → LocalSolutionAt 3 5 Ω 0 g

variable {n : ℕ}

def metricPair (A : Mat (Fin n)) (v w : Vec n) := dotProduct v (A.mulVec w)

private theorem pair_sum (A : Mat (Fin n)) (v w : Vec n) :
    metricPair A v w = ∑ i, ∑ j, A i j*v i*w j := by
  simp only [metricPair,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_congruence (T A : Mat (Fin n)) (v w : Vec n) :
    metricPair (T.transpose*A*T) v w = metricPair A (T.mulVec v) (T.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

def inverseChart (p : Vec n) (T : Mat (Fin n)) (y : Vec n) := T⁻¹.mulVec (y-p)

private def invLin (T : Mat (Fin n)) : Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap T⁻¹.mulVecLin

private theorem inverse_smooth (p : Vec n) (T : Mat (Fin n)) :
    ContDiff ℝ smoothOrder (inverseChart p T) :=
  (invLin T).contDiff.comp (contDiff_id.sub contDiff_const)

private theorem inverse_derivative (p : Vec n) (T : Mat (Fin n)) (y : Vec n) :
    HasFDerivAt (inverseChart p T) (invLin T) y := by
  have hy := (hasFDerivAt_id (𝕜:=ℝ) y).sub_const p
  simpa only [ContinuousLinearMap.comp_id] using
    (invLin T).hasFDerivAt.comp y hy

private theorem chart_after_inverse (p : Vec n) (T : Mat (Fin n)) (hT : IsUnit T) (y : Vec n) :
    chart p T (inverseChart p T y)=y := by
  simp only [chart,inverseChart,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv T
    ((Matrix.isUnit_iff_isUnit_det _).mp hT),Matrix.one_mulVec]
  abel

private theorem inverse_after_chart (p : Vec n) (T : Mat (Fin n)) (hT : IsUnit T) (x : Vec n) :
    inverseChart p T (chart p T x)=x := by
  simp only [chart,inverseChart,add_sub_cancel_left,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul T
    ((Matrix.isUnit_iff_isUnit_det _).mp hT),Matrix.one_mulVec]

theorem transfer {N : ℕ} {Ω : Set (Vec n)} {g : Vec n → Mat (Fin n)}
    (p : Vec n) (T : Mat (Fin n)) (hT : IsUnit T)
    (sol : LocalSolutionAt n N ((chart p T) ⁻¹' Ω) 0 (pullback g p T)) :
    LocalSolutionAt n N Ω p g := by
  obtain ⟨U,F,a,uo,zu,us,hF,ha,ap,emb,eq⟩ := sol
  let I := inverseChart p T
  have hI : ContDiff ℝ smoothOrder I := inverse_smooth p T
  have Ip : I p = 0 := by simp [I,inverseChart]
  let H : Vec n ≃ₜ Vec n := {
    toFun := I
    invFun := chart p T
    left_inv := chart_after_inverse p T hT
    right_inv := inverse_after_chart p T hT
    continuous_toFun := hI.continuous
    continuous_invFun := (chart_smooth p T (k:=1)).continuous }
  have maps : Set.MapsTo I (I ⁻¹' U) U := fun _ hx => hx
  refine ⟨I ⁻¹' U,F ∘ I,a ∘ I,uo.preimage hI.continuous,?_,?_,
    hF.comp hI.contDiffOn maps,ha.comp hI.contDiffOn maps,fun x hx => ap (I x) hx,
    emb.comp (H.isEmbedding.restrict maps),?_⟩
  · simpa only [Set.mem_preimage,Ip] using zu
  · intro x hx
    have := us (maps hx)
    change chart p T (I x) ∈ Ω at this
    rwa [chart_after_inverse p T hT] at this
  · intro x hx v w
    have hf := (hF.contDiffAt (uo.mem_nhds (maps hx))).differentiableAt (by simp [smoothOrder])
    have dx : HasFDerivAt (F ∘ I) ((fderiv ℝ F (I x)).comp (invLin T)) x :=
      hf.hasFDerivAt.comp x (inverse_derivative p T x)
    rw [dx.fderiv]
    change (∑ i, fderiv ℝ F (I x) (T⁻¹.mulVec v) i * fderiv ℝ F (I x) (T⁻¹.mulVec w) i) =
      a (I x) * _
    rw [eq (I x) (maps hx),← pair_sum,← pair_sum]
    unfold pullback
    rw [pair_congruence,chart_after_inverse p T hT]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T
      ((Matrix.isUnit_iff_isUnit_det _).mp hT), Matrix.one_mulVec]

theorem normalized_implies_conformal35 (local35 : Normalized35) : LocalConformal35 := by
  intro Ω p g hΩ hp hsm hg
  obtain ⟨T,hT,_,op,z,base,pd,sm⟩ := normalize_metric hΩ p hp hsm hg
  exact transfer p T hT (local35 _ _ op z sm pd base)

#print axioms pair_congruence
#print axioms transfer
#print axioms normalized_implies_conformal35
end
end Schlafli.CoordinateTransfer
