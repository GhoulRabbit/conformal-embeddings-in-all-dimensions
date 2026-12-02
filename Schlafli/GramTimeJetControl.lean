import Schlafli.GramPhysicalTime

set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

namespace Schlafli.GramTimeJetControl
open GeometricGramAngular GramPhysicalRegularity GramPhysicalPerturbation GramPhysicalTime
open GeometricFourierControl ThreeMovingPencil ThreeMovingGeometry FrequencyGain
open scoped ContDiff
noncomputable section
attribute [local irreducible] entry

abbrev Pair := Matrices × Matrices
abbrev JetsT (n : ℕ) := Fin (n+1) → Pair
def tangent (p : Index) (V : Pair) (d : Direction) :=
  fderiv ℝ (fun A => entry A d p.1 p.2) V.1 V.2

private theorem smooth_base (p : Index) :
    ContDiff ℝ ∞ (fun v : Matrices × Direction => entry v.1 v.2 p.1 p.2) := by
  apply smooth_entry Prod.fst Prod.snd ∞ _ contDiff_snd
  intro a b c
  exact (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp contDiff_fst))

private theorem smooth_tangent (p : Index) :
    ContDiff ℝ ∞ (fun v : Pair × Direction => tangent p v.1 v.2) := by
  let H (v : Pair × Direction) (A : Matrices) := entry A v.2 p.1 p.2
  have sh : ContDiff ℝ ∞ H.uncurry := (smooth_base p).comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact sh.fderiv_apply contDiff_fst.fst contDiff_fst.snd (by simp)

def jetT (p : Index) : (n : ℕ) → JetsT n → Direction → ℂ
  | 0, U, d => tangent p (U 0) d
  | n+1, U, d => fderiv ℝ (fun V => jetT p n V d) (fun s => U s.castSucc) (fun s => U s.succ)

private theorem smooth_T (p : Index) (n : ℕ) :
    ContDiff ℝ ∞ (fun v : JetsT n × Direction => jetT p n v.1 v.2) := by
  induction n with
  | zero => exact (smooth_tangent p).comp (((contDiff_apply ℝ _ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd)
  | succ n ih =>
    let H (v : JetsT (n+1) × Direction) (U : JetsT n) := jetT p n U v.2
    have sh : ContDiff ℝ ∞ H.uncurry := ih.comp (contDiff_snd.prodMk contDiff_fst.snd)
    exact sh.fderiv_apply (contDiff_pi.mpr (fun s => (contDiff_apply ℝ _ s.castSucc).comp contDiff_fst))
      (contDiff_pi.mpr (fun s => (contDiff_apply ℝ _ s.succ).comp contDiff_fst)) (by simp)

def derivativesT (n : ℕ) (A : ℝ → Pair) (t : ℝ) : JetsT n := fun s => iteratedDeriv s.val A t

private theorem realizes (p : Index) (n : ℕ) (A : ℝ → Pair) (hA : ContDiff ℝ ∞ A)
    (d : Direction) (t : ℝ) :
    jetT p n (derivativesT n A t) d = iteratedDeriv n (fun u => tangent p (A u) d) t := by
  induction n generalizing t with
  | zero => simp [jetT,derivativesT]
  | succ n ih =>
    have eq : iteratedDeriv n (fun u => tangent p (A u) d) = (fun u => jetT p n (derivativesT n A u) d) :=
      funext (fun u => (ih u).symm)
    rw [iteratedDeriv_succ,eq]
    have ha : HasDerivAt (derivativesT n A) (fun s => iteratedDeriv (s.val+1) A t) t := by
      apply hasDerivAt_pi.mpr
      intro s
      rw [iteratedDeriv_succ]
      exact (hA.differentiable_iteratedDeriv s.val
        (by exact_mod_cast (WithTop.coe_lt_top s.val : (s.val : ℕ∞) < ⊤)) t).hasDerivAt
    have hj : DifferentiableAt ℝ (fun V : JetsT n => jetT p n V d) (derivativesT n A t) :=
      ((smooth_T p n).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    exact (hj.hasFDerivAt.comp_hasDerivAt t ha).deriv.symm

def pairField (D : Family) (t x y : ℝ) : Pair :=
  (lifted (D t) x y, deriv (fun r => lifted (D r) x y) t)

private theorem pair_smooth (D : Family) (hD : JointSmooth D) :
    ContDiff ℝ ∞ (fun v : ℝ × (ℝ × ℝ) => pairField D v.1 v.2.1 v.2.2) := by
  let H (v : ℝ × (ℝ × ℝ)) (r : ℝ) := lifted (D r) v.2.1 v.2.2
  have sh : ContDiff ℝ ∞ H.uncurry := hD.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact hD.prodMk (sh.fderiv_apply contDiff_fst contDiff_const (by simp))

theorem actual_time (D : Family) (hD : JointSmooth D) (z : Jet) (p : Index) (t : ℝ)
    (d : Direction) (x y : ℝ) :
    timeEntry D z p (t,d,x,y) = tangent p (pairField D t x y) d := by
  have a : ContDiff ℝ ∞ (fun r => lifted (D r) x y) :=
    hD.comp (contDiff_id.prodMk (contDiff_const (c := (x,y))))
  have h : DifferentiableAt ℝ (fun M => entry M d p.1 p.2) (lifted (D t) x y) :=
    ((smooth_base p).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have hv := (h.hasFDerivAt.comp_hasDerivAt t ((a.differentiable (by simp) t).hasDerivAt)).sub_const (refEntry z p d)
  simpa only [timeEntry,GramPhysicalTime.field,perturb,gramEntry,tangent,pairField,
    Function.comp_apply,entry,lifted] using hv.deriv

def jetCost (p : Index) (n : ℕ) (K : Set (JetsT n)) : ℝ :=
  |sSup ((fun v : JetsT n × Direction => ‖jetT p n v.1 v.2‖) '' (K ×ˢ directions))|

private theorem jet_bound (p : Index) (n : ℕ) (K : Set (JetsT n)) (hK : IsCompact K)
    (A : ℝ → Pair) (hA : ContDiff ℝ ∞ A) (t : ℝ) (h : derivativesT n A t ∈ K)
    (d : Direction) (hd : d ∈ directions) :
    ‖iteratedDeriv n (fun u => tangent p (A u) d) t‖ ≤ jetCost p n K := by
  rw [←realizes p n A hA d t]
  exact (le_csSup (((hK.prod directions_compact).image (smooth_T p n).continuous.norm).bddAbove)
    ⟨(_,d),⟨h,hd⟩,rfl⟩).trans (le_abs_self _)

def heads (K : Set (JetsT 4)) : Set (JetsT 0) := (fun U : JetsT 4 => fun _ : Fin 1 => U 0) '' K
def uniformCost (K : Set (JetsT 4)) (p : Index) := max (jetCost p 0 (heads K)) (jetCost p 4 K)

/-- The time-energy coefficient is now fixed by a compact subset of the
finite-dimensional fourth spatial jet space of (A,∂t A). In particular
it is independent of the varying smooth input, the point and the time. -/
theorem uniform_time (K : Set (JetsT 4)) (hK : IsCompact K) (p : Index)
    (D : Family) (hD : JointSmooth D) (z : Jet) (t a b : ℝ) (ht : t ∈ Set.Icc a b)
    (jets : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      derivativesT 4 (fun u => pairField D t u y) x ∈ K ∧
      derivativesT 4 (fun u => pairField D t x u) y ∈ K)
    (d : Direction) (hd : d ∈ directions) :
    0 ≤ uniformCost K p ∧ PeriodicFour (fun x y => timeEntry D z p (t,d,x,y)) (uniformCost K p) := by
  have hs := pair_smooth D hD
  have sx (y : ℝ) : ContDiff ℝ ∞ (fun u => pairField D t u y) :=
    hs.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have sy (x : ℝ) : ContDiff ℝ ∞ (fun u => pairField D t x u) :=
    hs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h0 : IsCompact (heads K) :=
    hK.image (continuous_pi (fun _ => continuous_apply (0 : Fin 5)))
  have data := (time_forms D hD z a b p).2.1 t ht d hd
  refine ⟨(abs_nonneg _).trans (le_max_left _ _),data.reg,data.px,data.py,?_,?_,?_⟩
  · intro x hx y hy
    simp only [actual_time D hD]
    have head : derivativesT 0 (fun u => pairField D t u y) x ∈ heads K := by
      refine ⟨_,(jets x hx y hy).1,?_⟩
      funext q
      have e : q=0 := Fin.ext (by omega)
      subst q
      rfl
    exact (jet_bound p 0 _ h0 _ (sx y) x head d hd).trans (le_max_left _ _)
  · intro y hy x hx
    simp only [actual_time D hD]
    exact (jet_bound p 4 _ hK _ (sx y) x (jets x hx y hy).1 d hd).trans (le_max_right _ _)
  · intro x hx y hy
    simp only [actual_time D hD]
    exact (jet_bound p 4 _ hK _ (sy x) y (jets x hx y hy).2 d hd).trans (le_max_right _ _)

#print axioms actual_time
#print axioms uniform_time
end
end Schlafli.GramTimeJetControl
