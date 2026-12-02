import Schlafli.FourierLowerGuard
import Schlafli.PhysicalChartExtension

namespace Schlafli.FourierStageGeometry
open FourierRawJetBounds FourierSeedTube FourierSeedBackground FourierLowerGuard FourierChartJets
open MovingCoefficientJetGuard ThreeMovingPencil MovingMetricIdentity ThreePolynomialSeed ThreeParameterMap
open PhysicalChartExtension
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time

def scalarSeed := quad ThreeReferenceData.schouten
theorem scalar_smooth : ContDiff ℝ ∞ scalarSeed := by
  unfold scalarSeed quad ThreePolynomialSeed.dot act
  repeat' first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | apply ContDiff.mul | apply ContDiff.add

def Signs (s : ℝ) (u : FourierSeedTube.P→ParameterVariation.T) (v : FourierSeedTube.P→ParameterVariation.N)
    (w : FourierSeedTube.P→ℝ) := ∀ p∈Metric.closedBall (0:FourierSeedTube.P) 1, 0 < 1+s*w p ∧
      let z := actualJet s u v p
      2 < (pivot z).det ∧ 4 < (time z).det
theorem ball_signs :
    ∃ τ : ℝ, 0<τ ∧ ∀ s : ℝ, |s|≤τ → ∀ u v (w : FourierSeedTube.P→ℝ),
    (∀ i, Bound 7 τ (fun p => u p i)) → (∀ i, Bound 7 τ (fun p => v p i)) → Bound 0 τ w →
    Signs s (cubic+u) (seedNormal+v) (scalarSeed+w) := by
  let K := Metric.closedBall (0:FourierSeedTube.P) 1
  have compact : IsCompact K := isCompact_closedBall _ _
  have comp := compact.image seed_smooth.continuous
  obtain ⟨r,hr,sub⟩ := comp.exists_cthickening_subset_open (s:=rawSeed '' K) (t:=Ω) isOpen_interior
    (fun _ ⟨p,_,e⟩ => e ▸ seed_inside p)
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn scalar_smooth.continuous.continuousOn
  let D := 2+|B|
  have hd : 0<D := by dsimp [D]; positivity
  let τ := min r (min 1 (1/D))
  have ht : 0<τ := lt_min hr (lt_min zero_lt_one (one_div_pos.mpr hd))
  refine ⟨τ,ht,?_⟩
  intro s hs u v w hu hv hw p hp
  have wt : |w p|≤τ := by simpa [Real.norm_eq_abs] using hw.size 0 le_rfl p
  have e := actual_add s cubic u seedNormal v cubic_smooth (assemble_pi ht.le hu).smooth normal_smooth (assemble_pi ht.le hv).smooth p
  have b : ‖actualJet s u v p‖ ≤ τ := by simpa using (actual_bound 5 ht.le hs u v hu hv).size 0 (by decide) p
  have inside : actualJet s (cubic+u) (seedNormal+v) p∈Ω := by
    apply sub (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨p,hp,rfl⟩ ?_)
    change dist (actualJet s (cubic+u) (seedNormal+v) p) (rawSeed p)≤r
    rw [e,dist_eq_norm,rawSeed,add_sub_cancel_left]; exact b.trans (min_le_left _ _)
  have signs := interior_subset (s:={z : Jet | 2 < (pivot z).det ∧ 4 < (time z).det}) inside
  refine ⟨?_,signs⟩
  have seedbound : |scalarSeed p|≤|B| := (by simpa using hB p hp : |scalarSeed p| ≤ B).trans (le_abs_self _)
  have scalarBound : |(scalarSeed+w) p| < D := (abs_add_le _ _).trans_lt (by
    dsimp [D]; linarith [wt.trans ((min_le_right r _).trans (min_le_left 1 (1/D)))] )
  have mulBound : |s*(scalarSeed+w) p|<1 := by
    rw [abs_mul]
    calc
      _ ≤ (1/D)*|(scalarSeed+w) p| := mul_le_mul_of_nonneg_right
        (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) (abs_nonneg _)
      _ < (1/D)*D := mul_lt_mul_of_pos_left scalarBound (one_div_pos.mpr hd)
      _ = 1 := one_div_mul_cancel hd.ne'
  linarith [(abs_lt.mp mulBound).1]

private theorem enlarge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k C D} {f : FourierSeedTube.P→E}
    (h : Bound k C f) (le : C≤D) : Bound k D f := ⟨h.smooth,fun j hj x => (h.size j hj x).trans le⟩

attribute [local irreducible] actualJet cubic seedNormal series scalarSeed Signs

/-- The same constants work for every accumulated trigonometric update and
for every sign entering the physical inverse on the unit ball. -/
theorem fourier_backgrounds (a b : ℝ) :
    ∃ CB : ℝ, 0≤CB ∧ ∃ η : ℝ, 0<η ∧ ∃ K : Set (GramTimeJetControl.JetsT 4), IsCompact K ∧
    ∀ {ι : Type} (J : Finset ι) (T : ι→ℝ), (∀ j∈J,1≤T j) →
    ∀ (U : ι→Fin 3→NewtonTorusSmoothing.Field) (V : ι→Fin 2→NewtonTorusSmoothing.Field)
      (W : ι→Fin 1→NewtonTorusSmoothing.Field) (s : ℝ), |s|≤η →
    (∀ i, ∑ j∈J,multiplier 7 * NewtonTorusSmoothing.normAt 10 (NewtonTorusSmoothing.smooth (T j) (U j i))≤η) →
    (∀ i, ∑ j∈J,multiplier 7 * NewtonTorusSmoothing.normAt 10 (NewtonTorusSmoothing.smooth (T j) (V j i))≤η) →
    (∑ j∈J,multiplier 7 * NewtonTorusSmoothing.normAt 10 (NewtonTorusSmoothing.smooth (T j) (W j 0))≤η) →
    let u := cubic+series J T U
    let v := seedNormal+series J T V
    let w := scalarSeed+(fun p => series J T W p 0)
    (∃ g : UniformJetEvolution.Background a b (rawSeed 0) K CB, g.D=actualPrincipal s u v ∧ g.E=actualLower s u v) ∧
    Signs s u v w := by
  obtain ⟨CB,hCB,η,hη,K,hK,go⟩ := geometric_stages a b
  obtain ⟨τ,hτ,sg⟩ := ball_signs
  refine ⟨CB,hCB,min η τ,lt_min hη hτ,K,hK,?_⟩
  intro ι J T hT U V W s hs bu bv bw
  have su := fun i => series_bound J T hT U i (bu i)
  have sv := fun i => series_bound J T hT V i (bv i)
  have sw := (series_bound J T hT W 0 bw).weaken (show 0≤7 by decide)
  constructor
  · obtain ⟨g,hg,he⟩ := go s (hs.trans (min_le_left _ _)) (series J T U) (series J T V) (fun i => enlarge (su i) (min_le_left _ _))
      (fun i => enlarge (sv i) (min_le_left _ _))
    exact ⟨g,hg,he⟩
  · have cert := sg s (hs.trans (min_le_right _ _)) (series J T U) (series J T V) (fun p => series J T W p 0)
      (fun i => enlarge (su i) (min_le_right _ _)) (fun i => enlarge (sv i) (min_le_right _ _))
      (enlarge sw (min_le_right _ _))
    exact cert

#print axioms fourier_backgrounds
end
end Schlafli.FourierStageGeometry
