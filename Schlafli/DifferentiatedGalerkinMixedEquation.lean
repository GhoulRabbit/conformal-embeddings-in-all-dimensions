import Schlafli.DifferentiatedGalerkinMixedWords
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Schlafli.DifferentiatedGalerkinMixedEquation
open Set Filter PhysicalGalerkin SpatialJetCalculus SpatialJetSmooth SpatialJetGradient
open SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open DifferentiatedGalerkinMixedWords
open scoped Topology ContDiff
noncomputable section

def ent {a b : ℝ} (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b) :
    Entry → Family a b
  | .first j i l => A j i l
  | .lower i l => B i l

def axis {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (u : Slab a b) (t : ℝ) := lift ab u (t,x)
def jet {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (q : ℕ) (u : Slab a b) := iteratedDeriv q (axis ab x u)

def value {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ)
    (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (v : Term) (t : ℝ) := eval (fun q e s => jet ab x q (ent A B e s) t)
    (fun q i s => jet ab x q (f i s) t) (fun i s => axis ab x (U i s) t) v

private theorem sum_value {α} (g : Term → ℂ) (hg : ∀ x y, g (.add x y)=g x+g y) (hz : g .zero=0)
    (l : List α) (u : α → Term) : g (total l u)=applyList l (fun i => g (u i)) := by
  induction l with
  | nil => exact hz
  | cons j l ih => rw [total,hg,ih];rfl

private theorem axis_list {α} {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (t : ℝ) (l : List α) (u : α → Slab a b) :
    axis ab x (applyList l u) t=applyList l (fun i => axis ab x (u i) t) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (axis ab x (u j) t+·) ih

private theorem ev_piece {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (t : ℝ)
    (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (i l : Comps) (j : Option (Fin 2)) (s : Word) :
    value ab x A B f U (piece i l j s) t=
      axis ab x ((match j with
        | none => product (B i l) (U l)
        | some d => product (A d i l) (shifted (U l) d)) s) t := by
  let ev := fun v => value ab x A B f U v t
  change ev (total _ _) = _
  rw [sum_value ev (fun _ _ => rfl) rfl]
  cases j <;> unfold product <;> rw [axis_list] <;>
    apply congrArg (applyList (splits s)) <;> funext p <;> simp [ev,value,eval,jet,ent,axis,lift,slice,shifted]

theorem ev_equation {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (t : ℝ)
    (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (i : Comps) (s : Word) : value ab x A B f U (DifferentiatedGalerkinMixedWords.equation i s) t=axis ab x (rhs A B f U i s) t := by
  have evAdd (v w : Term) : value ab x A B f U (.add v w) t=value ab x A B f U v t+value ab x A B f U w t := rfl
  have evF : value ab x A B f U (.force 0 i s) t=axis ab x (f i s) t := by simp [value,eval,jet]
  simp only [DifferentiatedGalerkinMixedWords.equation,total,evAdd,evF,ev_piece]
  simp [value,eval,axis,lift,slice,SpatialJetCalculus.rhs,Fin.sum_univ_three,zero_add,add_zero,add_assoc]

private theorem axis_smooth {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (u : Slab a b)
    (h : ContDiffOn ℝ ∞ (lift ab u) (region a b)) :
    ContDiffOn ℝ ∞ (axis ab x u) (Ioo a b) :=
  h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr => ⟨hr,mem_univ _⟩)

private theorem jet_step {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ) (q : ℕ) (u : Slab a b)
    (h : ContDiffOn ℝ ∞ (lift ab u) (region a b)) (t : ℝ) (ht : t∈Ioo a b) :
    HasDerivAt (jet ab x q u) (jet ab x (q+1) u t) t := by
  have hq (n : ℕ) : ContDiffOn ℝ ∞ (jet ab x n u) (Ioo a b) := by
    induction n with
    | zero => simpa [jet] using axis_smooth ab x u h
    | succ n ih => simpa only [jet,iteratedDeriv_succ] using ih.deriv_of_isOpen isOpen_Ioo (m:=∞) (by simp)
  have d := ((hq q).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
  simpa [jet,iteratedDeriv_succ] using d.hasDerivAt

theorem value_step {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ)
    (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (aJ : ∀ j i l, Tower (A j i l)) (bJ : ∀ i l, Tower (B i l)) (fJ : ∀ i, Tower (f i)) (uJ : ∀ i, Tower (U i))
    (aR : ∀ j i l, smooth ab ∞ (A j i l)) (bR : ∀ i l, smooth ab ∞ (B i l)) (fR : ∀ i, smooth ab ∞ (f i))
    (eqn : ∀ i t, t∈Ioo a b → HasDerivAt (slice ab (U i [])) (slice ab (rhs A B f U i []) t) t)
    (v : Term) (t : ℝ) (ht : t∈Ioo a b) :
    HasDerivAt (value ab x A B f U v) (value ab x A B f U (diff v) t) t := by
  induction v with
  | zero => exact hasDerivAt_const t 0
  | state i s =>
    have d := time_step ab (U i) (rhs A B f U i) (uJ i) (rhs_tower _ _ _ _ aJ bJ fJ uJ i) (eqn i) s t ht
    have e := ((ContinuousMap.evalCLM ℝ (dx x) : Field →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t d)
    change HasDerivAt _ (value ab x A B f U (DifferentiatedGalerkinMixedWords.equation i s) t) t
    rw [ev_equation]; exact e
  | force q i s => exact jet_step ab x q _ (fR i s) t ht
  | add v w hv hw => exact hv.add hw
  | coeff q e s v hv =>
    have reg : smooth ab ∞ (ent A B e) := by cases e with | first j i l => exact aR j i l | lower i l => exact bR i l
    exact (jet_step ab x q _ (reg s) t ht).mul hv

/-- Any time derivative of any true spatial jet is a concrete expression in spatial
solution jets and actual coefficient/forcing derivatives, with no time derivatives of u. -/
theorem eliminate {a b : ℝ} (ab : a≤b) (x : ℝ×ℝ)
    (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (aJ : ∀ j i l, Tower (A j i l)) (bJ : ∀ i l, Tower (B i l)) (fJ : ∀ i, Tower (f i)) (uJ : ∀ i, Tower (U i))
    (aR : ∀ j i l, smooth ab ∞ (A j i l)) (bR : ∀ i l, smooth ab ∞ (B i l)) (fR : ∀ i, smooth ab ∞ (f i))
    (eqn : ∀ i t, t∈Ioo a b → HasDerivAt (slice ab (U i [])) (slice ab (rhs A B f U i []) t) t)
    (q : ℕ) (i : Comps) (s : Word) (t : ℝ) (ht : t∈Ioo a b) :
    jet ab x q (U i s) t=value ab x A B f U (iterate q (.state i s)) t := by
  induction q generalizing t with
  | zero => simp [jet,iterate,value,eval]
  | succ q ih =>
    have eq : jet ab x q (U i s) =ᶠ[𝓝 t] value ab x A B f U (iterate q (.state i s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using ih z hz
    have h := value_step ab x A B f U aJ bJ fJ uJ aR bR fR eqn (iterate q (.state i s)) t ht
    change iteratedDeriv (q+1) _ t = _
    rw [iteratedDeriv_succ,show iterate (q+1) (.state i s)=diff (iterate q (.state i s)) from Function.iterate_succ_apply' _ _ _]
    exact eq.deriv_eq.trans h.deriv

#print axioms eliminate
end
end Schlafli.DifferentiatedGalerkinMixedEquation
