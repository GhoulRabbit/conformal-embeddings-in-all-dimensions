import Conformal49.Lower.Map
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.StarOrdered

/-! An analytic positive definite metric germ admitting no smooth weighted
Euclidean eight-dimensional Gram representation. No immersion hypothesis is needed. -/
namespace Conformal49.Sharpness
open Set Filter DirectionalJetWords Matrix
open scoped ContDiff Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def pair (i j : Fin 4) : Fin 10 := ![![0,4,5,6],![4,1,7,8],![5,7,2,9],![6,8,9,3]] i j

def matrixOf (a : Fin 10 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => a (pair i j)
def weight (a : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![a 0-a 4-a 5-a 6,a 1-a 4-a 7-a 8,a 2-a 5-a 7-a 9,a 3-a 6-a 8-a 9,
    a 4,a 5,a 6,a 7,a 8,a 9]
def frame : Matrix (Fin 10) (Fin 4) ℝ :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],
    ![1,1,0,0],![1,0,1,0],![1,0,0,1],![0,1,1,0],![0,1,0,1],![0,0,1,1]]

theorem frame_inj : Function.Injective frame.mulVec := by
  intro u v h
  funext i
  fin_cases i
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 0
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 1
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 2
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 3

theorem matrix_pos {a : Fin 10 → ℝ} (h : ∀ r, 0 < weight a r) : (matrixOf a).PosDef := by
  have eq : matrixOf a = frameᴴ * diagonal (weight a) * frame := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,pair,frame,weight,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ] <;> ring
  rw [eq]
  exact (Matrix.PosDef.diagonal h).conjTranspose_mul_mul_same frame_inj

def good := {a : Fin 10 → ℝ | ∀ r, 0 < weight a r}
theorem good_open : IsOpen good := by
  have eq : good = ⋂ r : Fin 10, {a : Fin 10 → ℝ | 0 < weight a r} := by ext; simp [good]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro r
  apply isOpen_lt continuous_const
  fin_cases r <;> simp [weight] <;> fun_prop

def originJet : J 32 := ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
theorem zero_letters : letters originJet = [] := rfl
def vals (v : Outputs) (x : E) (r : Fin 10) := polynomial (fun u => v (r,u)) x
def metric (v : Outputs) (x : E) : Matrix (Fin 4) (Fin 4) ℝ := matrixOf (vals v x)
theorem vals_zero (v : Outputs) (r : Fin 10) : vals v 0 r = v (r,originJet) :=
  poly_extract (fun u => v (r,u)) originJet

theorem dim_J32 : Fintype.card (J 32) = 58905 := by
  simp only [J,Fintype.card_sigma,Fintype.card_fin]
  decide
theorem dim_J33 : Fintype.card (J 33) = 66045 := by
  simp only [J,Fintype.card_sigma,Fintype.card_fin]
  decide
theorem dimensions : Module.finrank ℝ Inputs = 587265 ∧ Module.finrank ℝ Outputs = 589050 := by
  simp only [Inputs,InIx,Outputs,OutIx,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,dim_J32,dim_J33]
  decide

theorem exists_bad : ∃ v : Outputs, vals v 0 ∈ good ∧ v ∉ range jetMap := by
  have dense := jetMap_smooth.dense_compl_range_of_finrank_lt_finrank
    (show Module.finrank ℝ Inputs < Module.finrank ℝ Outputs by rw [dimensions.1,dimensions.2]; decide)
  have op : IsOpen {v : Outputs | vals v 0 ∈ good} := by
    apply good_open.preimage
    apply continuous_pi
    intro r
    simpa only [vals_zero] using (continuous_apply (r,originJet) : Continuous fun v : Outputs => v (r,originJet))
  have pos : ({v : Outputs | vals v 0 ∈ good} : Set Outputs).Nonempty := by
    refine ⟨fun q => (![4,4,4,4,1,1,1,1,1,1] : Fin 10 → ℝ) q.1,?_⟩
    change ∀ r : Fin 10, 0 < weight _ r
    intro r
    simp only [funext (vals_zero (fun q => (![4,4,4,4,1,1,1,1,1,1] : Fin 10 → ℝ) q.1))]
    fin_cases r <;> first | (change (0:ℝ) < 4-1-1-1; norm_num) | (change (0:ℝ) < 1; norm_num)
  obtain ⟨v,hv,hr⟩ := dense.inter_open_nonempty _ op pos
  exact ⟨v,hv,hr⟩


def powerPoly (j : Fin 4) (n : ℕ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.X j ^ n * MvPolynomial.C (n.factorial : ℝ)⁻¹

theorem polynomial_witness {k : ℕ} (v : J k → ℝ) :
    ∃ P : MvPolynomial (Fin 4) ℝ, ∀ x : E, polynomial v x = MvPolynomial.eval x P := by
  classical
  refine ⟨∑ u : J k, MvPolynomial.C (v u) *
    (powerPoly 0 u.1.val * powerPoly 1 u.2.1.val * powerPoly 2 u.2.2.1.val *
      powerPoly 3 u.2.2.2.val), ?_⟩
  intro x
  simp [polynomial, atIndex, basisFn, pw, powerPoly, div_eq_mul_inv]

theorem component_dir {U : Set E} (op : IsOpen U) {F : E → Fin 8 → ℝ}
    (hf : ContDiffOn ℝ ∞ F U) {x : E} (hx : x ∈ U) (i : Fin 4) (t : Fin 8) :
    dir (e i) (fun y => F y t) x = fderiv ℝ F x (e i) t := by
  have h := (hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have q := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 8 => ℝ) t).hasFDerivAt.comp x h.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L (e i)) q.fderiv

/-- A positive definite polynomial metric excludes a conformal immersion. F and the
positive factor need only be smooth on their proposed open neighborhood. -/
theorem polynomial_germ_no_conformal_eight :
    ∃ (Ω : Set E) (g : E → Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen Ω ∧ (0:E) ∈ Ω ∧
      (∀ i j, ∃ P : MvPolynomial (Fin 4) ℝ, ∀ x, g x i j = MvPolynomial.eval x P) ∧
      (∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) univ) ∧ (∀ x ∈ Ω, (g x).PosDef) ∧
      ¬ ∃ (U : Set E) (F : E → Fin 8 → ℝ) (a : E → ℝ),
        IsOpen U ∧ (0:E) ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ a U ∧
        (∀ x ∈ U, 0 < a x) ∧ ∀ x ∈ U, ∀ v w : E,
          (∑ t : Fin 8, fderiv ℝ F x v t * fderiv ℝ F x w t) =
          a x * (∑ i : Fin 4, ∑ j : Fin 4, g x i j * v i * w j) := by
  obtain ⟨z,hpos,hbad⟩ := exists_bad
  let Ω : Set E := (vals z) ⁻¹' good
  have op : IsOpen Ω := good_open.preimage <| continuous_pi fun r => (poly_smooth (r:=∞) _).continuous
  refine ⟨Ω,metric z,op,hpos,fun i j => polynomial_witness (fun u => z (pair i j,u)),fun i j => (poly_smooth (r:=ω) (fun u => z (pair i j,u))).analyticOnNhd,
    fun x hx => matrix_pos hx,?_⟩
  rintro ⟨U,F,a,hU,h0,_,hF,ha,hp,he⟩
  let b := fun x => (a x)⁻¹
  have hb : ContDiffOn ℝ ∞ b U := ha.inv (fun x hx => (hp x hx).ne')
  apply hbad
  refine ⟨encode b F 0,?_⟩
  funext q
  rw [jetMap_correct hU hF hb h0]
  have eq : EqOn (fun y => ∑ t : Fin 8,
      b y * dir (e (ixL q.1)) (fun v => F v t) y * dir (e (ixR q.1)) (fun v => F v t) y)
      (polynomial (fun u => z (q.1,u))) U := by
    intro y hy
    -- Test the metric equation on two coordinate basis vectors.
    have ent : (∑ i : Fin 4, ∑ j : Fin 4, metric z y i j * e (ixL q.1) i * e (ixR q.1) j) =
        polynomial (fun u => z (q.1,u)) y := by
      have proj (i j : Fin 4) : (∑ k : Fin 4, ∑ l : Fin 4, metric z y k l * e i k * e j l) =
          metric z y i j := by
        classical
        simp [e,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_ite,ite_mul]
      rw [proj]
      have recPair (r : Fin 10) : pair (ixL r) (ixR r) = r := by fin_cases r <;> rfl
      simp [metric,matrixOf,vals,recPair]
    have hh' := he y hy (e (ixL q.1)) (e (ixR q.1))
    rw [ent] at hh'
    simp_rw [component_dir hU hF hy]
    simp only [mul_assoc,← Finset.mul_sum]
    rw [hh']
    dsimp [b]
    field_simp [(hp y hy).ne']
  rw [W_congr hU eq _ h0,poly_extract]

end
end Conformal49.Sharpness

#print axioms Conformal49.Sharpness.polynomial_germ_no_conformal_eight

