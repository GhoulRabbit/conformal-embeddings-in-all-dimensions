import Schlafli.UniformJetEvolution

namespace Schlafli.MovingCoefficientJetGuard
open ThreeMovingPencil ThreeMovingGeometry ThreePolynomialEnergy GramPhysicalPerturbation
open GramPhysicalTime GramPhysicalRegularity GeometricGramAngular UniformJetEvolution
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
scoped instance matrixEntryNorm : NormedAddCommGroup Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 3 → Fin 3 → ℝ))
scoped instance matrixEntrySpace : NormedSpace ℝ Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 3 → Fin 3 → ℝ))
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time ThreeMovingPencil.normalized

private theorem matrix_smooth {Ω : Set Jet}
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det) :
    ContDiffOn ℝ ∞ referenceMatrices Ω := by
  apply contDiffOn_pi.mpr
  intro a
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have fst (k : Fin 2) (p q : I) : ContDiffOn ℝ ∞ (fun z : Jet => z.2.1 k p q) Ω :=
    ((contDiff_apply ℝ ℝ q).comp ((contDiff_apply ℝ _ p).comp
      ((contDiff_apply ℝ _ k).comp contDiff_snd.fst))).contDiffOn
  have snd (k : Fin 2) (p q r : I) : ContDiffOn ℝ ∞ (fun z : Jet => z.2.2 k p q r) Ω :=
    ((contDiff_apply ℝ ℝ r).comp ((contDiff_apply ℝ _ q).comp ((contDiff_apply ℝ _ p).comp
      ((contDiff_apply ℝ _ k).comp contDiff_snd.snd)))).contDiffOn
  have hf (d : Transverse) : ContDiffOn ℝ ∞ (fun x : Jet => normalized x d i j) Ω := by
    refine ThreeSmoothChart.normalized_on (E:=Jet) (Ω:=Ω) (n:=∞)
      (fun z : Jet => z) (fun _ => d) contDiffOn_fst fst snd contDiffOn_const ?_ ?_ i j
    · simpa only using hp
    · simpa only using ht
  fin_cases a
  · exact hf (1,0)
  · exact hf (0,1)

abbrev Raw (n : ℕ) := Fin (n+1) → Jet
theorem matrix_smooth_at {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det) (x : Jet) (hx : x ∈ Ω) :
    ContDiffAt ℝ ∞ referenceMatrices x := (matrix_smooth hp ht x hx).contDiffAt (ho.mem_nhds hx)
def spatialData (n : ℕ) (Z : ℝ → Jet) (t : ℝ) : Raw n := fun s => iteratedDeriv s.val Z t

/-- Differentiate both coefficient matrices as functions of the actual moving
first/second-derivative data; only the finite spatial list enters. -/
def derivativeMap : (n : ℕ) → Raw n → Matrices
  | 0, U => referenceMatrices (U 0)
  | n+1, U => fderiv ℝ (derivativeMap n) (fun s => U s.castSucc) (fun s => U s.succ)

private theorem smooth_at (n : ℕ) (U : Raw n) (h : ContDiffAt ℝ ∞ referenceMatrices (U 0)) :
    ContDiffAt ℝ ∞ (derivativeMap n) U := by
  induction n with
  | zero => exact h.comp U (contDiff_apply ℝ _ (0 : Fin 1)).contDiffAt
  | succ n ih =>
    let trunc := fun (V : Raw (n+1)) (i : Fin (n+1)) => V i.castSucc
    let tail := fun (V : Raw (n+1)) (i : Fin (n+1)) => V i.succ
    have a : ContDiff ℝ ∞ trunc := contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _)
    have b : ContDiff ℝ ∞ tail := contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _)
    have s := (ih (trunc U) h).fderiv_right (m:=∞) (by simp)
    exact (s.comp U a.contDiffAt).clm_apply b.contDiffAt

private theorem realizes (n : ℕ) (Z : ℝ → Jet) (hZ : ContDiff ℝ ∞ Z)
    (h : ∀ r, ContDiffAt ℝ ∞ referenceMatrices (Z r)) (t : ℝ) :
    derivativeMap n (spatialData n Z t) = iteratedDeriv n (fun r => referenceMatrices (Z r)) t := by
  induction n generalizing t with
  | zero => simp [derivativeMap,spatialData]
  | succ n ih =>
    have eq : iteratedDeriv n (fun u => referenceMatrices (Z u)) =
        (fun u => derivativeMap n (spatialData n Z u)) := funext (fun u => (ih u).symm)
    rw [iteratedDeriv_succ,eq]
    have hv : HasDerivAt (spatialData n Z) (fun s => iteratedDeriv (s.val+1) Z t) t := by
      apply hasDerivAt_pi.mpr
      intro s
      rw [iteratedDeriv_succ]
      exact (hZ.differentiable_iteratedDeriv s.val
        (by exact_mod_cast (WithTop.coe_lt_top s.val : (s.val : ℕ∞) < ⊤)) t).hasDerivAt
    have g := smooth_at n (spatialData n Z t) (by simpa [spatialData] using h t)
    exact ((g.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv).deriv.symm

private def truncate (s : Fin 5) (U : Raw 4) (i : Fin (s.val+1)) : Jet := U ⟨i.val,by omega⟩

def coefficientJet (U : Raw 4) : Jets 4 := fun s => derivativeMap s.val (truncate s U)

private theorem jet_cont (U : Raw 4) (h : ContDiffAt ℝ ∞ referenceMatrices (U 0)) :
    ContinuousAt coefficientJet U := by
  apply continuousAt_pi.mpr
  intro s
  have he : truncate s U 0 = U 0 := rfl
  have cont : Continuous (truncate s) := continuous_pi (fun _ => continuous_apply _)
  exact (smooth_at s.val (truncate s U) (he ▸ h)).continuousAt.comp cont.continuousAt

theorem actual_jet (Z : ℝ → Jet) (hZ : ContDiff ℝ ∞ Z)
    (h : ∀ r, ContDiffAt ℝ ∞ referenceMatrices (Z r)) (t : ℝ) :
    coefficientJet (spatialData 4 Z t) = derivatives 4 (fun r => referenceMatrices (Z r)) t := by
  funext s
  exact realizes s.val Z hZ h t

/-- A single raw-jet tolerance works at every point and for every physical
curve whose coefficient chart and fourth spatial jet range are fixed. -/
theorem common_raw_radius {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det)
    (K : Set (Raw 4)) (hK : IsCompact K) (sub : ∀ U ∈ K, U 0 ∈ Ω) (z : Jet) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Z S : ℝ → Jet), ContDiff ℝ ∞ Z → ContDiff ℝ ∞ S →
      (∀ r, Z r ∈ Ω) → (∀ r, S r ∈ Ω) → (∀ r, referenceMatrices (S r)=referenceMatrices z) →
      ∀ t, spatialData 4 Z t ∈ K → spatialData 4 S t ∈ K →
      ‖spatialData 4 Z t-spatialData 4 S t‖ < δ →
      ‖derivatives 4 (fun r => referenceMatrices (Z r)) t-frozenJet 4 (referenceMatrices z)‖ ≤
        jetRadius (referenceMatrices z) := by
  have good (x : Jet) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ referenceMatrices x :=
    (matrix_smooth hp ht x hx).contDiffAt (ho.mem_nhds hx)
  have cc : ContinuousOn coefficientJet K := fun U hU => (jet_cont U (good _ (sub U hU))).continuousWithinAt
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous cc)
    (jetRadius (referenceMatrices z)) (radius_positive _)
  refine ⟨δ,hδ,?_⟩
  intro Z S hz hs hzΩ hsΩ same t hZ hS near
  have e := mod _ hZ _ hS (by simpa [dist_eq_norm] using near)
  rw [dist_eq_norm, actual_jet Z hz (fun r => good _ (hzΩ r)),
    actual_jet S hs (fun r => good _ (hsΩ r)),funext same,const_jet] at e
  exact e.le

theorem seed_reference_fixed (d t d₀ t₀) :
    referenceMatrices (seed d t) = referenceMatrices (seed d₀ t₀) := by
  funext i
  fin_cases i <;> simp [referenceMatrices,normalized_seed]

/-- Smoothness of the time-dependent D in the evolution follows by composing
the moving geometric second jet with the actual normalized coefficient map. -/
theorem joint_of_raw {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det)
    (Z : ℝ → PrincipalBridge.Torus → Jet)
    (smooth : ContDiff ℝ ∞ (fun v : ℝ × (ℝ × ℝ) => Z v.1 (v.2.1,v.2.2)))
    (image : ∀ r x y : ℝ, Z r (x,y) ∈ Ω) :
    JointSmooth (fun t j x => referenceMatrices (Z t x) j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  exact ((matrix_smooth hp ht _ (image v.1 v.2.1 v.2.2)).contDiffAt
    (ho.mem_nhds (image v.1 v.2.1 v.2.2))).comp v smooth.contDiffAt

abbrev RawField := ℝ → PrincipalBridge.Torus → Jet
def physical (Z : RawField) : Family := fun t j x => referenceMatrices (Z t x) j
def rawSmooth (Z : RawField) := ContDiff ℝ ∞ (fun v : ℝ × (ℝ × ℝ) => Z v.1 (v.2.1,v.2.2))
def stays (Z : RawField) (Ω : Set Jet) := ∀ t x y : ℝ, Z t (x,y) ∈ Ω
def xJet (Z : RawField) (t x y : ℝ) := spatialData 4 (fun r : ℝ => Z t (r,y)) x
def yJet (Z : RawField) (t x y : ℝ) := spatialData 4 (fun r : ℝ => Z t (x,r)) y
def nearby (K : Set (Raw 4)) (δ : ℝ) (U V : Raw 4) := U ∈ K ∧ V ∈ K ∧ ‖U-V‖ < δ

/-- One δ before every moving background and moving reference.  This is
the exact JointSmooth / Close interface of the universal evolution. -/
theorem physical_guard {Ω : Set Jet} (ho : IsOpen Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot x).det) (ht : ∀ x ∈ Ω, 4 < (time x).det)
    (K : Set (Raw 4)) (hK : IsCompact K) (sub : ∀ U ∈ K, U 0 ∈ Ω) (z : Jet) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Z S : RawField), rawSmooth Z → rawSmooth S → stays Z Ω → stays S Ω →
      (∀ t x y : ℝ, referenceMatrices (S t (x,y)) = referenceMatrices z) →
      ∀ I : Set ℝ, (∀ t ∈ I, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        nearby K δ (xJet Z t x y) (xJet S t x y) ∧ nearby K δ (yJet Z t x y) (yJet S t x y)) →
      JointSmooth (physical Z) ∧ ∀ t ∈ I, Close (referenceMatrices z) (physical Z t) := by
  obtain ⟨δ,hδ,estimate⟩ := common_raw_radius ho hp ht K hK sub z
  refine ⟨δ,hδ,?_⟩
  intro Z S hZ hS zΩ sΩ same I close
  refine ⟨joint_of_raw ho hp ht Z hZ zΩ,?_⟩
  intro t hI x hx y hy
  obtain ⟨bx,by'⟩ := close t hI x hx y hy
  have cx (V : RawField) (hv : rawSmooth V) : ContDiff ℝ ∞ (fun r : ℝ => V t (r,y)) :=
    hv.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have cy (V : RawField) (hv : rawSmooth V) : ContDiff ℝ ∞ (fun r : ℝ => V t (x,r)) :=
    hv.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact ⟨estimate _ _ (cx Z hZ) (cx S hS) (fun r => zΩ t r y) (fun r => sΩ t r y)
      (fun r => same t r y) x bx.1 bx.2.1 bx.2.2,
    estimate _ _ (cy Z hZ) (cy S hS) (fun r => zΩ t x r) (fun r => sΩ t x r)
      (fun r => same t x r) y by'.1 by'.2.1 by'.2.2⟩

#print axioms common_raw_radius
#print axioms joint_of_raw
#print axioms physical_guard
end
end Schlafli.MovingCoefficientJetGuard
