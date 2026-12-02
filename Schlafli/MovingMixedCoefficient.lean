import Schlafli.MovingCoefficientJetGuard

namespace Schlafli.MovingMixedCoefficient
open MovingCoefficientJetGuard GramTimeJetControl GramPhysicalPerturbation
open ThreeMovingPencil ThreeMovingGeometry
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000

abbrev MixedRaw := Jet × Jet
abbrev RawList (n : ℕ) := Fin (n+1) → MixedRaw

def tangentMap (v : MixedRaw) : Pair := (referenceMatrices v.1,fderiv ℝ referenceMatrices v.1 v.2)

private theorem tangent_smooth (v : MixedRaw) (h : ContDiffAt ℝ ∞ referenceMatrices v.1) :
    ContDiffAt ℝ ∞ tangentMap v :=
  (h.comp v contDiffAt_fst).prodMk (((h.fderiv_right (by simp)).comp v contDiffAt_fst).clm_apply contDiffAt_snd)

def spatial (n : ℕ) (Z : ℝ → MixedRaw) (t : ℝ) : RawList n := fun s => iteratedDeriv s.val Z t
def nextDerivative : (n : ℕ) → RawList n → Pair
  | 0, U => tangentMap (U 0)
  | n+1, U => fderiv ℝ (nextDerivative n) (fun s => U s.castSucc) (fun s => U s.succ)

private theorem smooth_at (n : ℕ) (U : RawList n) (h : ContDiffAt ℝ ∞ referenceMatrices (U 0).1) :
    ContDiffAt ℝ ∞ (nextDerivative n) U := by
  induction n with
  | zero => exact (tangent_smooth _ h).comp U (contDiff_apply ℝ _ (0 : Fin 1)).contDiffAt
  | succ n ih =>
    let trunc := fun (V : RawList (n+1)) (i : Fin (n+1)) => V i.castSucc
    let tail := fun (V : RawList (n+1)) (i : Fin (n+1)) => V i.succ
    have a : ContDiff ℝ ∞ trunc := contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _)
    have b : ContDiff ℝ ∞ tail := contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _)
    exact (((ih (trunc U) h).fderiv_right (m:=∞) (by simp)).comp U a.contDiffAt).clm_apply b.contDiffAt

private theorem formula (n : ℕ) (Z : ℝ → MixedRaw) (hz : ContDiff ℝ ∞ Z)
    (h : ∀ r, ContDiffAt ℝ ∞ referenceMatrices (Z r).1) (t : ℝ) :
    nextDerivative n (spatial n Z t) = iteratedDeriv n (fun u => tangentMap (Z u)) t := by
  induction n generalizing t with
  | zero => simp [spatial,nextDerivative]
  | succ n ih =>
    have eq : iteratedDeriv n (fun u => tangentMap (Z u)) =
        (fun u => nextDerivative n (spatial n Z u)) := funext (fun u => (ih u).symm)
    rw [iteratedDeriv_succ,eq]
    have hv : HasDerivAt (spatial n Z) (fun s => iteratedDeriv (s.val+1) Z t) t := by
      apply hasDerivAt_pi.mpr
      intro s
      rw [iteratedDeriv_succ]
      exact (hz.differentiable_iteratedDeriv s.val
        (by exact_mod_cast (WithTop.coe_lt_top s.val : (s.val : ℕ∞) < ⊤)) t).hasDerivAt
    have g := smooth_at n (spatial n Z t) (by simpa [spatial] using h t)
    exact ((g.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv).deriv.symm

def induced (U : RawList 4) : JetsT 4 :=
  fun s => nextDerivative s.val (fun i => U ⟨i.val,by omega⟩)

private theorem cont_induced (U : RawList 4) (h : ContDiffAt ℝ ∞ referenceMatrices (U 0).1) :
    ContinuousAt induced U := by
  apply continuousAt_pi.mpr
  intro s
  let c (V : RawList 4) (i : Fin (s.val+1)) := V ⟨i.val,by omega⟩
  have u0 : c U 0 = U 0 := rfl
  exact (smooth_at s.val (c U) (u0 ▸ h)).continuousAt.comp (continuous_pi (f:=c)
    (fun _ => continuous_apply _)).continuousAt

def pairRaw (Z : RawField) (t x y : ℝ) : MixedRaw :=
  (Z t (x,y),deriv (fun r => Z r (x,y)) t)

private theorem smooth_pair (Z : RawField) (hz : rawSmooth Z) :
    ContDiff ℝ ∞ (fun v : ℝ × (ℝ × ℝ) => pairRaw Z v.1 v.2.1 v.2.2) := by
  let H (v : ℝ × (ℝ × ℝ)) (r : ℝ) := Z r (v.2.1,v.2.2)
  have sh : ContDiff ℝ ∞ H.uncurry := hz.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact hz.prodMk (sh.fderiv_apply contDiff_fst contDiff_const (by simp))

private theorem pair_eq (Z : RawField) (hz : rawSmooth Z) (t x y : ℝ)
    (h : ContDiffAt ℝ ∞ referenceMatrices (Z t (x,y))) :
    pairField (physical Z) t x y = tangentMap (pairRaw Z t x y) := by
  have s : ContDiff ℝ ∞ (fun r : ℝ => Z r (x,y)) := hz.comp (contDiff_id.prodMk (contDiff_const (c := (x,y))))
  have hf : HasFDerivAt referenceMatrices (fderiv ℝ referenceMatrices (Z t (x,y))) (Z t (x,y)) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  refine Prod.ext ?_ ?_
  · rfl
  · simpa only [pairField,physical,GramPhysicalRegularity.lifted,tangentMap,pairRaw,Function.comp_apply] using
      (hf.comp_hasDerivAt t ((s.differentiable (by simp) t).hasDerivAt)).deriv

/-- Compact range of the mixed jets of the original second jet maps to one
compact K for every Newton background in the classical evolution. -/
theorem common_mixed_range {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det)
    (S : Set (RawList 4)) (hS : IsCompact S) (sub : ∀ U ∈ S, (U 0).1 ∈ Ω) :
    IsCompact (induced '' S) ∧ ∀ (Z : RawField), rawSmooth Z → stays Z Ω → ∀ t x y : ℝ,
      spatial 4 (fun u => pairRaw Z t u y) x ∈ S → spatial 4 (fun u => pairRaw Z t x u) y ∈ S →
      derivativesT 4 (fun u => pairField (physical Z) t u y) x ∈ induced '' S ∧
      derivativesT 4 (fun u => pairField (physical Z) t x u) y ∈ induced '' S := by
  have good (v : Jet) (hv : v ∈ Ω) := MovingCoefficientJetGuard.matrix_smooth_at ho hp ht v hv
  refine ⟨hS.image_of_continuousOn (fun U hU => (cont_induced U (good _ (sub U hU))).continuousWithinAt),?_⟩
  intro Z hz inside t x y hx hy
  have eq (r s : ℝ) := pair_eq Z hz t r s (good _ (inside t r s))
  have smooth := smooth_pair Z hz
  have sx : ContDiff ℝ ∞ (fun r => pairRaw Z t r y) :=
    smooth.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have sy : ContDiff ℝ ∞ (fun r => pairRaw Z t x r) :=
    smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  refine ⟨⟨_,hx,?_⟩,⟨_,hy,?_⟩⟩
  · funext s
    simp only [derivativesT,eq]
    exact formula s.val _ sx (fun r => good _ (inside t r y)) x
  · funext s
    simp only [derivativesT,eq]
    exact formula s.val _ sy (fun r => good _ (inside t x r)) y

/-- Both compact sets are measured on the original moving second jet. The
output K and the raw tolerance δ precede the entire collection of fields. -/
theorem principal_inputs {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det)
    (S : Set (MovingCoefficientJetGuard.Raw 4)) (hS : IsCompact S) (subS : ∀ U ∈ S, U 0 ∈ Ω)
    (T : Set (RawList 4)) (hT : IsCompact T) (subT : ∀ U ∈ T, (U 0).1 ∈ Ω) (z : Jet) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set (JetsT 4), IsCompact K ∧
      ∀ (Z S₀ : RawField), rawSmooth Z → rawSmooth S₀ → stays Z Ω → stays S₀ Ω →
      (∀ t x y : ℝ, referenceMatrices (S₀ t (x,y)) = referenceMatrices z) →
      ∀ I : Set ℝ, (∀ t ∈ I, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        (nearby S δ (xJet Z t x y) (xJet S₀ t x y) ∧ nearby S δ (yJet Z t x y) (yJet S₀ t x y)) ∧
        spatial 4 (fun u => pairRaw Z t u y) x ∈ T ∧ spatial 4 (fun u => pairRaw Z t x u) y ∈ T) →
      GramPhysicalTime.JointSmooth (physical Z) ∧ (∀ t ∈ I, UniformJetEvolution.Close (referenceMatrices z) (physical Z t)) ∧
      ∀ t ∈ I, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        derivativesT 4 (fun u => pairField (physical Z) t u y) x ∈ K ∧
        derivativesT 4 (fun u => pairField (physical Z) t x u) y ∈ K := by
  obtain ⟨δ,hδ,close⟩ := physical_guard ho hp ht S hS subS z
  have mix := common_mixed_range ho hp ht T hT subT
  refine ⟨δ,hδ,_,mix.1,?_⟩
  intro Z S₀ hz hs inZ inS fixed I bounds
  have h := close Z S₀ hz hs inZ inS fixed I (fun t ht x hx y hy => (bounds t ht x hx y hy).1)
  exact ⟨h.1,h.2,fun t ht x hx y hy => mix.2 Z hz inZ t x y (bounds t ht x hx y hy).2.1
    (bounds t ht x hx y hy).2.2⟩

theorem matrix_continuous (D : GramPhysicalTime.Family) (h : GramPhysicalTime.JointSmooth D)
    (t : ℝ) (a : Fin 2) (i j : Fin 3) : Continuous (fun y => D t a y i j) := by
  have q : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenQuotientMap_mk
  apply (q.prodMap q).continuous_comp_iff.mp
  have base : ContDiff ℝ ∞ (GramPhysicalRegularity.lifted (D t)).uncurry :=
    h.comp (contDiff_const.prodMk contDiff_id)
  exact ((contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp
    ((contDiff_apply ℝ _ a).comp base))).continuous

/-- Realize a raw field as an actual element of the universal class.
The continuity on the quotient space is obtained from its periodic lift. -/
theorem backgrounds_of_raw {a b : ℝ} {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det)
    (S : Set (MovingCoefficientJetGuard.Raw 4)) (hS : IsCompact S) (subS : ∀ U ∈ S, U 0 ∈ Ω)
    (T : Set (RawList 4)) (hT : IsCompact T) (subT : ∀ U ∈ T, (U 0).1 ∈ Ω) (z : Jet) (CB : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set (JetsT 4), IsCompact K ∧ ∀ (Z S₀ : RawField),
      rawSmooth Z → rawSmooth S₀ → stays Z Ω → stays S₀ Ω →
      (∀ t x y : ℝ, referenceMatrices (S₀ t (x,y)) = referenceMatrices z) →
      (∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        (nearby S δ (xJet Z t x y) (xJet S₀ t x y) ∧ nearby S δ (yJet Z t x y) (yJet S₀ t x y)) ∧
        spatial 4 (fun u => pairRaw Z t u y) x ∈ T ∧ spatial 4 (fun u => pairRaw Z t x u) y ∈ T) →
      ∀ E : ℝ → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat,
      GramPhysicalTime.JointSmooth (GeometricClassicalJetEvolution.lowerFamily E) →
      (∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        let L := GramPhysicalRegularity.lifted (GeometricClassicalJetEvolution.lowerFamily E t)
        ‖GeometricGramAngular.derivatives 4 (fun s => L s y) x‖ ≤ CB ∧
        ‖GeometricGramAngular.derivatives 4 (fun s => L x s) y‖ ≤ CB) →
      ∃ g : UniformJetEvolution.Background a b z K CB, g.D=physical Z ∧ g.E=E := by
  obtain ⟨δ,hδ,K,hK,guard⟩ := principal_inputs ho hp ht S hS subS T hT subT z
  refine ⟨δ,hδ,K,hK,?_⟩
  intro Z S₀ hZ hs zΩ sΩ same bounds E low lowB
  obtain ⟨joint,close,mixed⟩ := guard Z S₀ hZ hs zΩ sΩ same (Set.Icc a b) bounds
  let g : UniformJetEvolution.Background a b z K CB := {
    D := physical Z
    cd := matrix_continuous _ joint
    joint := joint
    close := close
    timeJets := mixed
    E := E
    ce := fun t => matrix_continuous _ low t 0
    lowSmooth := fun _ _ => low.comp (contDiff_const.prodMk contDiff_id)
    lowJets := lowB }
  exact ⟨g,rfl,rfl⟩

#print axioms common_mixed_range
#print axioms principal_inputs
#print axioms backgrounds_of_raw
end
end Schlafli.MovingMixedCoefficient
