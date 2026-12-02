import Schlafli.GramPhysicalPerturbation

namespace Schlafli.GramPhysicalTime
open GeometricGramAngular GramPhysicalRegularity GramPhysicalPerturbation GeometricFourierControl
open ThreeMovingPencil ThreeMovingGeometry ThreePolynomialEnergy FrequencyGain
open scoped ContDiff
noncomputable section

abbrev Family := ℝ → Fin 2 → PrincipalBridge.Torus → Mat
abbrev Params := ℝ × Direction × (ℝ × ℝ)

def JointSmooth (D : Family) :=
  ContDiff ℝ ∞ (fun v : ℝ × (ℝ × ℝ) => lifted (D v.1) v.2.1 v.2.2)

def field (D : Family) (z : Jet) (p : Index) (v : Params) : ℂ :=
  perturb (D v.1) z p v.2.1 v.2.2.1 v.2.2.2

def timeEntry (D : Family) (z : Jet) (p : Index) (v : Params) : ℂ :=
  deriv (fun r => field D z p (r,v.2)) v.1

private theorem smooth_field (D : Family) (hD : JointSmooth D) (z : Jet) (p : Index) :
    ContDiff ℝ ∞ (field D z p) := by
  let A (v : Params) := lifted (D v.1) v.2.2.1 v.2.2.2
  have ca : ContDiff ℝ ∞ A := hD.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have cg := smooth_entry A (fun v => v.2.1) ∞ (fun a i j => (contDiff_apply ℝ ℝ j).comp
    ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ a).comp ca))) contDiff_snd.fst p.1 p.2
  have cr := smooth_entry (fun _ : Params => referenceMatrices z) (fun v => v.2.1) ∞
    (fun _ _ _ => contDiff_const) contDiff_snd.fst p.1 p.2
  have eq : (fun v : Params => entry (referenceMatrices z) v.2.1 p.1 p.2) =
      (fun v => refEntry z p v.2.1) := funext fun v => reference_entry z v.2.1 p
  rw [eq] at cr
  exact cg.sub cr

private theorem smooth_time (D : Family) (hD : JointSmooth D) (z : Jet) (p : Index) :
    ContDiff ℝ ∞ (timeEntry D z p) := by
  let H (v : Params) (r : ℝ) := field D z p (r,v.2)
  have sh : ContDiff ℝ ∞ H.uncurry := (smooth_field D hD z p).comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact sh.fderiv_apply contDiff_fst contDiff_const (by simp)

private theorem smooth_partial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P → ℝ → ℂ) (h : ContDiff ℝ ∞ F.uncurry) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : P × ℝ => iteratedDeriv n (F z.1) z.2) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let H (p : P × ℝ) (t : ℝ) := iteratedDeriv n (F p.1) t
    have sh : ContDiff ℝ ∞ H.uncurry := ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    simp only [iteratedDeriv_succ]
    exact sh.fderiv_apply contDiff_snd contDiff_const (by simp)

def component (D : Family) (z : Jet) (p : Index) (s : Fin 3) (v : Params) : ℂ :=
  if s=0 then timeEntry D z p v else if s=1 then
    iteratedDeriv 4 (fun x => timeEntry D z p (v.1,v.2.1,x,v.2.2.2)) v.2.2.1 else
    iteratedDeriv 4 (fun y => timeEntry D z p (v.1,v.2.1,v.2.2.1,y)) v.2.2.2

private theorem component_cont (D : Family) (hD : JointSmooth D) (z : Jet) (p : Index) (s : Fin 3) :
    Continuous (component D z p s) := by
  have h := smooth_time D hD z p
  let X (v : Params) (x : ℝ) := timeEntry D z p (v.1,v.2.1,x,v.2.2.2)
  let Y (v : Params) (y : ℝ) := timeEntry D z p (v.1,v.2.1,v.2.2.1,y)
  have sx : ContDiff ℝ ∞ X.uncurry := h.comp (contDiff_fst.fst.prodMk
    (contDiff_fst.snd.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd.snd)))
  have sy : ContDiff ℝ ∞ Y.uncurry := h.comp (contDiff_fst.fst.prodMk
    (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.fst.prodMk contDiff_snd)))
  fin_cases s
  · simpa [component] using h.continuous
  · simpa [component,X] using ((smooth_partial X sx 4).comp
      (contDiff_id.prodMk contDiff_snd.snd.fst)).continuous
  · simpa [component,Y] using ((smooth_partial Y sy 4).comp
      (contDiff_id.prodMk contDiff_snd.snd.snd)).continuous

def domain (a b : ℝ) : Set Params :=
  Set.Icc a b ×ˢ directions ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

private theorem domain_compact (a b : ℝ) : IsCompact (domain a b) :=
  isCompact_Icc.prod (directions_compact.prod (isCompact_Icc.prod isCompact_Icc))

/-- A common bound for the real time derivative and its two pure fourth
spatial derivatives, computed as maxima on the time-space-direction cylinder. -/
def timeCost (D : Family) (z : Jet) (a b : ℝ) (p : Index) : ℝ :=
  ∑ s : Fin 3, |sSup ((fun v => ‖component D z p s v‖) '' domain a b)|

theorem timeCost_nonneg (D : Family) (z : Jet) (a b : ℝ) (p : Index) : 0 ≤ timeCost D z a b p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem comp_le (D : Family) (hD : JointSmooth D) (z : Jet) (p : Index)
    (a b : ℝ) (s : Fin 3) {v : Params} (hv : v ∈ domain a b) :
    ‖component D z p s v‖ ≤ timeCost D z a b p := by
  have bd := ((domain_compact a b).image (component_cont D hD z p s).norm).bddAbove
  have m : ‖component D z p s v‖ ≤ sSup ((fun v => ‖component D z p s v‖) '' domain a b) :=
    le_csSup bd ⟨v,hv,rfl⟩
  exact (m.trans (le_abs_self _)).trans (Finset.single_le_sum (fun (i : Fin 3) _ =>
    abs_nonneg (sSup ((fun v => ‖component D z p i v‖) '' domain a b))) (Finset.mem_univ s))

theorem time_forms (D : Family) (hD : JointSmooth D) (z : Jet) (a b : ℝ) (p : Index) :
    (∀ d, Continuous (fun v : ℝ × (ℝ × ℝ) => timeEntry D z p (v.1,d,v.2))) ∧
    (∀ t ∈ Set.Icc a b, ∀ d ∈ directions,
      PeriodicFour (fun x y => timeEntry D z p (t,d,x,y)) (timeCost D z a b p)) ∧
    ∀ t d x y, HasDerivAt (fun r => perturb (D r) z p d x y) (timeEntry D z p (t,d,x,y)) t := by
  have h := smooth_time D hD z p
  have pd (d : Direction) :
      ContDiff ℝ ∞ (fun v : ℝ × (ℝ × ℝ) => timeEntry D z p (v.1,d,v.2)) :=
    h.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  refine ⟨fun d => (pd d).continuous,?_,?_⟩
  · intro t ht d hd
    have sp : ContDiff ℝ ∞ (fun xy : ℝ × ℝ => timeEntry D z p (t,d,xy)) :=
      h.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    refine ⟨sp.of_le (WithTop.coe_le_coe.mpr (le_top : (4:ℕ∞) ≤ ⊤)),?_,?_,?_,?_,?_⟩
    · intro y x
      simp [timeEntry,field,perturb,gramEntry,AddCircle.coe_add_period]
    · intro x y
      simp [timeEntry,field,perturb,gramEntry,AddCircle.coe_add_period]
    · intro x hx y hy
      simpa [component] using comp_le D hD z p a b 0 (v:=(t,d,x,y)) ⟨ht,hd,hx,hy⟩
    · intro y hy x hx
      simpa [component] using comp_le D hD z p a b 1 (v:=(t,d,x,y)) ⟨ht,hd,hx,hy⟩
    · intro x hx y hy
      simpa [component] using comp_le D hD z p a b 2 (v:=(t,d,x,y)) ⟨ht,hd,hx,hy⟩
  · intro t d x y
    have s : ContDiff ℝ ∞ (fun r => field D z p (r,d,x,y)) :=
      (smooth_field D hD z p).comp (contDiff_id.prodMk contDiff_const)
    exact (s.differentiable (by simp) t).hasDerivAt

#print axioms time_forms
end
end Schlafli.GramPhysicalTime
