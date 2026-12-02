import Schlafli.SharpnessMap
import Schlafli.ConformalTarget
import Mathlib.Data.Real.StarOrdered

/-! An analytic positive definite metric germ admitting no smooth weighted
Euclidean four-dimensional Gram representation. No immersion hypothesis is needed. -/
namespace Schlafli.Sharpness
open Set Filter DirectionalJetWords Matrix
open scoped ContDiff Topology BigOperators
noncomputable section
def pair (i j : Fin 3) : Fin 6 := ![![0,3,4],![3,1,5],![4,5,2]] i j

def matrixOf (a : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => a (pair i j)
def weight (a : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![a 0-a 3-a 4,a 1-a 3-a 5,a 2-a 4-a 5,a 3,a 4,a 5]
def frame : Matrix (Fin 6) (Fin 3) ℝ :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1]]

theorem frame_inj : Function.Injective frame.mulVec := by
  intro u v h
  funext i
  fin_cases i
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 0
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 1
  · simpa [frame,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 2

theorem matrix_pos {a : Fin 6 → ℝ} (h : ∀ r, 0 < weight a r) : (matrixOf a).PosDef := by
  have eq : matrixOf a = frameᴴ * diagonal (weight a) * frame := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,pair,frame,weight,Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ] <;> ring
  rw [eq]
  exact (Matrix.PosDef.diagonal h).conjTranspose_mul_mul_same frame_inj

def good := {a : Fin 6 → ℝ | ∀ r, 0 < weight a r}
theorem good_open : IsOpen good := by
  have eq : good = ⋂ r : Fin 6, {a : Fin 6 → ℝ | 0 < weight a r} := by ext; simp [good]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro r
  apply isOpen_lt continuous_const
  fin_cases r <;> simp [weight] <;> fun_prop

def originJet : J 12 := ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
theorem zero_letters : letters originJet = [] := rfl
def vals (v : Outputs) (x : E) (r : Fin 6) := polynomial (fun u => v (r,u)) x
def metric (v : Outputs) (x : E) : Matrix (Fin 3) (Fin 3) ℝ := matrixOf (vals v x)
theorem vals_zero (v : Outputs) (r : Fin 6) : vals v 0 r = v (r,originJet) :=
  poly_extract (fun u => v (r,u)) originJet

theorem dim_J12 : Fintype.card (J 12) = 455 := by
  simp only [J,Fintype.card_sigma,Fintype.card_fin]
  decide
theorem dim_J13 : Fintype.card (J 13) = 560 := by
  simp only [J,Fintype.card_sigma,Fintype.card_fin]
  decide
theorem dimensions : Module.finrank ℝ Inputs = 2695 ∧ Module.finrank ℝ Outputs = 2730 := by
  simp only [Inputs,InIx,Outputs,OutIx,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,dim_J12,dim_J13]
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
    refine ⟨fun q => (![3,3,3,1,1,1] : Fin 6 → ℝ) q.1,?_⟩
    change ∀ r : Fin 6, 0 < weight _ r
    intro r
    simp only [funext (vals_zero (fun q => (![3,3,3,1,1,1] : Fin 6 → ℝ) q.1))]
    fin_cases r <;> first | (change (0:ℝ) < 3-1-1; norm_num) | (change (0:ℝ) < 1; norm_num)
  obtain ⟨v,hv,hr⟩ := dense.inter_open_nonempty _ op pos
  exact ⟨v,hv,hr⟩

theorem component_dir {U : Set E} (op : IsOpen U) {F : E → Fin 4 → ℝ}
    (hf : ContDiffOn ℝ ∞ F U) {x : E} (hx : x ∈ U) (i : Fin 3) (t : Fin 4) :
    dir (e i) (fun y => F y t) x = fderiv ℝ F x (e i) t := by
  have h := (hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have q := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) t).hasFDerivAt.comp x h.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L (e i)) q.fderiv

/-- Section 6, Proposition 6.1. Metric coefficients are analytic; F and the
positive factor need only be smooth on their proposed open neighborhood. -/
theorem analytic_germ_no_conformal_four :
    ∃ (Ω : Set E) (g : E → Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen Ω ∧ (0:E) ∈ Ω ∧
      (∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) univ) ∧ (∀ x ∈ Ω, (g x).PosDef) ∧
      ¬ ∃ (U : Set E) (F : E → Fin 4 → ℝ) (a : E → ℝ),
        IsOpen U ∧ (0:E) ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ a U ∧
        (∀ x ∈ U, 0 < a x) ∧ ∀ x ∈ U, ∀ v w : E,
          (∑ t : Fin 4, fderiv ℝ F x v t * fderiv ℝ F x w t) =
          a x * (∑ i : Fin 3, ∑ j : Fin 3, g x i j * v i * w j) := by
  obtain ⟨z,hpos,hbad⟩ := exists_bad
  let Ω : Set E := (vals z) ⁻¹' good
  have op : IsOpen Ω := good_open.preimage <| continuous_pi fun r => (poly_smooth (r:=∞) _).continuous
  refine ⟨Ω,metric z,op,hpos,fun i j => (poly_smooth (r:=ω) (fun u => z (pair i j,u))).analyticOnNhd,
    fun x hx => matrix_pos hx,?_⟩
  rintro ⟨U,F,a,hU,h0,_,hF,ha,hp,he⟩
  let b := fun x => (a x)⁻¹
  have hb : ContDiffOn ℝ ∞ b U := ha.inv (fun x hx => (hp x hx).ne')
  apply hbad
  refine ⟨encode b F 0,?_⟩
  funext q
  rw [jetMap_correct hU hF hb h0]
  have eq : EqOn (fun y => ∑ t : Fin 4,
      b y * dir (e (ixL q.1)) (fun v => F v t) y * dir (e (ixR q.1)) (fun v => F v t) y)
      (polynomial (fun u => z (q.1,u))) U := by
    intro y hy
    -- Test the metric equation on two coordinate basis vectors.
    have ent : (∑ i : Fin 3, ∑ j : Fin 3, metric z y i j * e (ixL q.1) i * e (ixR q.1) j) =
        polynomial (fun u => z (q.1,u)) y := by
      have proj (i j : Fin 3) : (∑ k : Fin 3, ∑ l : Fin 3, metric z y k l * e i k * e j l) =
          metric z y i j := by
        classical
        simp [e,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_ite,ite_mul]
      rw [proj]
      have recPair (r : Fin 6) : pair (ixL r) (ixR r) = r := by fin_cases r <;> rfl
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
end Schlafli.Sharpness

namespace Schlafli

theorem verified_not_local_conformal34 : ¬ LocalMetricTarget 3 4 (fun a => 0 < a) := by
  obtain ⟨Ω,g,op,h0,ha,hpd,obs⟩ := Sharpness.analytic_germ_no_conformal_four
  intro universal
  have reg (i j) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => g x i j) Ω :=
    (ha i j).contDiff.contDiffOn
  obtain ⟨U,F,a,hU,hp,hsub,hF,hs,hpos,_,he⟩ := universal Ω 0 g op h0 reg hpd
  exact obs ⟨U,F,a,hU,hp,hsub,hF,hs,hpos,he⟩
end Schlafli
