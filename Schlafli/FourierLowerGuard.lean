import Schlafli.FourierSeedBackground
import Schlafli.GeometricInputRegularity

namespace Schlafli.FourierLowerGuard
open FourierSeedTube FourierChartJets FourierSeedBackground FourierRawJetBounds MovingCoefficientJetGuard
open GeometricGramAngular GramPhysicalRegularity ThreeMovingPencil RealCauchyRightInverse
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time ThreeMovingPencil.safeInv MovingEvolution.mix

/-- A common bound on four actual derivatives along any spatial slice,
from a compact set of raw curve jets and smoothness on the determinant chart. -/
theorem compact_composition (S : Set (Raw 4)) (hS : IsCompact S) (sub : ∀ U∈S,U 0∈Ω)
    (G : Jet → Matrices) (hG : ContDiffOn ℝ ∞ G Ω) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ (c : ℝ → Jet), ContDiff ℝ ∞ c → (∀ r,c r∈Ω) → ∀ r, spatialData 4 c r∈S →
      ‖derivatives 4 (fun r => G (c r)) r‖≤CB := by
  let A := (fun U : Raw 4 => U 0) '' S
  have hA : IsCompact A := hS.image (continuous_apply _)
  have subA : A ⊆ Ω := fun _ ⟨U,h,e⟩ => e ▸ sub U h
  have each (i : Fin 5) := hA.exists_bound_of_continuousOn
    ((hG.continuousOn_iteratedFDerivWithin (m:=i.val) (finite_le _) isOpen_interior.uniqueDiffOn).mono subA)
  choose B hB using each
  let C := ∑ i : Fin 5, |B i|
  have hc : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (continuousOn_id (s:=S))
  let D := max 1 R
  have hd : 1≤D := le_max_left _ _
  refine ⟨24*C*D^4,by positivity,?_⟩
  intro c hs inside r hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro s
  have out (i : ℕ) (hi : i ≤ s.val) : ‖iteratedFDerivWithin ℝ i G Ω (c r)‖≤C := by
    let j : Fin 5 := ⟨i,by omega⟩
    have u : c r∈A := ⟨_,hr,by simp [spatialData]⟩
    exact ((hB j _ u).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ j))
  have hInner (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ s.val) : ‖iteratedFDerivWithin ℝ i c Set.univ r‖≤D^i := by
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    let j : Fin 5 := ⟨i,by omega⟩
    exact ((norm_le_pi_norm (spatialData 4 c r) j).trans ((hR _ hr).trans (le_max_right 1 R))).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hd hi)
  have z := norm_iteratedFDerivWithin_comp_le hG hs.contDiffOn (finite_le s.val)
    isOpen_interior.uniqueDiffOn (uniqueDiffOn_univ (𝕜:=ℝ)) (fun x _ => inside x) (Set.mem_univ r) out hInner
  rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at z
  have fac : (s.val.factorial:ℝ)≤24 := by exact_mod_cast (Nat.factorial_le (show s.val≤4 by omega))
  exact z.trans (mul_le_mul (mul_le_mul_of_nonneg_right fac hc) (pow_le_pow_right₀ hd (by omega))
    (pow_nonneg (zero_le_one.trans hd) _) (by positivity))

def lowerMatrix (z : Jet) : Matrices := fun _ => zeroth z

theorem lower_smooth : ContDiffOn ℝ ∞ lowerMatrix Ω := by
  have first (a : Fin 2) (p q : I) : ContDiffOn ℝ ∞ (fun z : Jet => z.2.1 a p q) Ω :=
    ((contDiff_apply ℝ ℝ q).comp ((contDiff_apply ℝ _ p).comp ((contDiff_apply ℝ _ a).comp contDiff_snd.fst))).contDiffOn
  have second (a : Fin 2) (p q k : I) : ContDiffOn ℝ ∞ (fun z : Jet => z.2.2 a p q k) Ω :=
    ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ _ q).comp ((contDiff_apply ℝ _ p).comp
      ((contDiff_apply ℝ _ a).comp contDiff_snd.snd)))).contDiffOn
  apply contDiffOn_pi.mpr; intro a
  apply contDiffOn_pi.mpr; intro i
  apply contDiffOn_pi.mpr; intro j
  change ContDiffOn ℝ ∞ (fun z : Jet => zeroth z i j) Ω
  have signs (x : Jet) (hx : x∈Ω) := (interior_subset (s:={z : Jet | 2 < (pivot z).det ∧ 4 < (time z).det}) hx)
  refine GeometricInputRegularity.zeroth_on (E:=Jet) (Ω:=Ω) (n:=∞) (fun z : Jet => z) contDiffOn_fst first second ?_ ?_ i j

  · simpa only using (fun (x : Jet) (hx : x∈Ω) => And.left (signs x hx))
  · simpa only using (fun (x : Jet) (hx : x∈Ω) => And.right (signs x hx))

def actual (Z : RawField) : Lower := fun t p => zeroth (Z t p)

theorem for_raw (a b : ℝ) (S : Set (Raw 4)) (hS : IsCompact S) (sub : ∀ U∈S,U 0∈Ω) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ Z : RawField, rawSmooth Z → stays Z Ω → InSlices S Z a b → LowerControl a b CB (actual Z) := by
  obtain ⟨CB,hCB,go⟩ := compact_composition S hS sub lowerMatrix lower_smooth
  refine ⟨CB,hCB,?_⟩
  intro Z hz inside slices
  constructor
  · apply contDiff_iff_contDiffAt.mpr; intro p
    exact ((lower_smooth.contDiffAt (isOpen_interior.mem_nhds (inside p.1 p.2.1 p.2.2))).comp p hz.contDiffAt)
  · intro t ht x hx y hy
    have s := slices t ht x hx y hy
    exact ⟨go _ (hz.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))) (fun r => inside t r y) x s.1,
      go _ (hz.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))) (fun r => inside t x r) y s.2⟩

theorem geometric_stages (a b : ℝ) :
    ∃ CB : ℝ, 0≤CB ∧ ∃ η : ℝ, 0<η ∧ ∃ K : Set (GramTimeJetControl.JetsT 4), IsCompact K ∧
    ∀ s : ℝ, |s|≤η → ∀ (u : FourierSeedTube.P→ParameterVariation.T) (v : FourierSeedTube.P→ParameterVariation.N),
    (∀ i, Bound 7 η (fun p => u p i)) → (∀ i, Bound 7 η (fun p => v p i)) →
    let Z := pack (MovingMetricIdentity.actualJet s (ThreePolynomialSeed.cubic+u) (ThreeParameterMap.seedNormal+v))
    ∃ g : UniformJetEvolution.Background a b (rawSeed 0) K CB, g.D=physical Z ∧ g.E=actual Z := by
  obtain ⟨S,hS,sub,build⟩ := backgrounds_for a b
  obtain ⟨CB,hCB,low⟩ := for_raw a b S hS sub
  obtain ⟨η,hη,K,hK,go⟩ := build CB
  refine ⟨CB,hCB,η,hη,K,hK,?_⟩
  intro s hs u v hu hv
  have e : MovingMetricIdentity.actualJet s (ThreePolynomialSeed.cubic+u) (ThreeParameterMap.seedNormal+v)=
      rawSeed+MovingMetricIdentity.actualJet s u v :=
    funext (actual_add s _ u _ v ThreeParameterMap.cubic_smooth (assemble_pi hη.le hu).smooth
      ThreeParameterMap.normal_smooth (assemble_pi hη.le hv).smooth)
  dsimp only
  rw [e]
  exact go _ (actual_bound 5 hη.le hs u v hu hv) _ (low _)

#print axioms geometric_stages
end
end Schlafli.FourierLowerGuard
