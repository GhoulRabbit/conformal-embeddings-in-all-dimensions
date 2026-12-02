import Schlafli.FourierSeedTube

namespace Schlafli.FourierSeedBackground
open FourierSeedTube FourierChartJets ChartDirectionEstimate FourierRawJetBounds MovingCoefficientJetGuard
open MovingMixedCoefficient ThreeMovingPencil ThreeParameterMap ThreePolynomialSeed MovingMetricIdentity
open GramPhysicalRegularity GeometricClassicalJetEvolution
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000

abbrev Lower := ℝ → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat
def LowerControl (a b CB : ℝ) (E : Lower) := GramPhysicalTime.JointSmooth (lowerFamily E) ∧
  ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    let L := lifted (lowerFamily E t)
    ‖GeometricGramAngular.derivatives 4 (fun s => L s y) x‖ ≤ CB ∧
    ‖GeometricGramAngular.derivatives 4 (fun s => L x s) y‖ ≤ CB

/-- A single raw tolerance and a single compact mixed-jet range precede all
backgrounds. The two compact slice sets are constructed from the real seed. -/
def InSlices (S : Set (Raw 4)) (Z : RawField) (a b : ℝ) := ∀ t ∈ Set.Icc a b,
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, xJet Z t x y∈S ∧ yJet Z t x y∈S

theorem backgrounds_for (a b : ℝ) :
    ∃ S : Set (Raw 4), IsCompact S ∧ (∀ U ∈ S,U 0∈Ω) ∧ ∀ CB : ℝ,
    ∃ η : ℝ, 0<η ∧ ∃ K : Set (GramTimeJetControl.JetsT 4), IsCompact K ∧
    ∀ f : FourierSeedTube.P → Jet, Bound 5 η f → ∀ E : Lower,
      (let Z := pack (rawSeed+f)
       rawSmooth Z → stays Z Ω → InSlices S Z a b → LowerControl a b CB E) →
      ∃ g : UniformJetEvolution.Background a b (rawSeed 0) K CB,
        g.D=physical (pack (rawSeed+f)) ∧ g.E=E := by
  obtain ⟨θ,hθ,S,hS,subS,T,hT,subT,tube,tubes⟩ := common_sets a b
  refine ⟨S,hS,subS,?_⟩
  intro CB
  obtain ⟨δ,hδ,K,hK,guard⟩ := backgrounds_of_raw (a:=a) (b:=b) (Ω:=Ω) isOpen_interior
    (fun _ h => (interior_subset h).1) (fun _ h => (interior_subset h).2) S hS subS T hT subT (rawSeed 0) CB
  obtain ⟨L,hL,chartBound⟩ := chart_uniform (E:=Jet) φ PeriodicBallChart.physical_smooth
    (cylinder a b) (cylinder_compact a b)
  let A := chartFactor L
  have hA : 0 ≤ A := by dsimp [A,chartFactor]; positivity
  let η := min θ (δ/2)/(1+A)
  have hη : 0<η := div_pos (lt_min hθ (by linarith)) (by linarith)
  have leθ : η≤θ := (div_le_self (le_of_lt (lt_min hθ (show 0<δ/2 by linarith))) (by linarith : 1≤1+A)).trans (min_le_left _ _)
  have tiny : A*η ≤ min θ (δ/2) := by
    have h := (div_mul_cancel₀ (min θ (δ/2)) (by linarith : (1+A)≠0))
    change A*(min θ (δ/2)/(1+A)) ≤ _
    nlinarith [show 0 ≤ min θ (δ/2)/(1+A) from hη.le]
  refine ⟨η,hη,K,hK,?_⟩
  intro f hf E low
  let Z := pack (rawSeed+f)
  let F := f ∘ φ
  have hF : ContDiff ℝ ∞ F := hf.smooth.comp PeriodicBallChart.physical_smooth
  have eqZ : lift Z=trace+F := by rw [trace_eq]; rfl
  have hz : rawSmooth Z := show ContDiff ℝ ∞ (lift Z) from eqZ ▸ trace_smooth.add hF
  have inZ : stays Z Ω := by
    intro t x y
    let p := φ (t,x,y)
    apply tube p (PeriodicBallChart.global_physical_bound _)
    change ‖(rawSeed p+f p)-rawSeed p‖≤θ
    rw [add_sub_cancel_left]; exact (by simpa using hf.size 0 (by decide) p : ‖f p‖≤η).trans leθ
  have bounds : ∀ t∈Set.Icc a b, ∀ x∈Set.Icc (0:ℝ) 1, ∀ y∈Set.Icc (0:ℝ) 1,
      (nearby S δ (xJet Z t x y) (xJet S₀ t x y) ∧ nearby S δ (yJet Z t x y) (yJet S₀ t x y)) ∧
      spatial 4 (fun u => pairRaw Z t u y) x∈T ∧ spatial 4 (fun u => pairRaw Z t x u) y∈T := by
    intro t ht x hx y hy
    let p : Cyl := (t,x,y)
    have hp : p∈cylinder a b := ⟨ht,hx,hy⟩
    have axisGuard (d : Cyl) (hd : d∈({xaxis,yaxis} : Set Cyl)) (nd : ‖d‖≤1) :
        nearby S δ (axis (lift Z) d p) (axis trace d p) ∧ both (lift Z) d p∈T := by
      have h := jet_bounds F hF d p nd (mul_nonneg hA hη.le) (fun k hk => chartBound f hf hη.le k hk p hp)
      have tubeAt := tubes p hp d hd
      rw [eqZ,axis_add _ _ trace_smooth hF,both_add _ _ trace_smooth hF]
      have u : ‖(axis trace d p+axis F d p)-axis trace d p‖ ≤ min θ (δ/2) := by
        rw [add_sub_cancel_left]; exact h.1.trans tiny
      have v : ‖(both trace d p+both F d p)-both trace d p‖ ≤ θ := by
        rw [add_sub_cancel_left]; exact h.2.trans (tiny.trans (min_le_left _ _))
      exact ⟨⟨tubeAt.1 _ (u.trans (min_le_left _ _)),tubeAt.1 _ (by simpa using hθ.le),
        lt_of_le_of_lt (u.trans (min_le_right _ _)) (by linarith)⟩,tubeAt.2 _ v⟩
    have xx := axisGuard xaxis (by simp) (by simp [xaxis,Prod.norm_def])
    have yy := axisGuard yaxis (by simp) (by simp [yaxis,Prod.norm_def])
    have eqx := x_eq Z hz (t,x,y)
    have eqy := y_eq Z hz (t,x,y)
    have eqsx := x_eq S₀ trace_smooth (t,x,y)
    have eqsy := y_eq S₀ trace_smooth (t,x,y)
    have eqmx := mixed_x Z hz (t,x,y)
    have eqmy := mixed_y Z hz (t,x,y)
    dsimp only at eqx eqy eqsx eqsy eqmx eqmy
    rw [eqx,eqy,eqsx,eqsy,eqmx,eqmy]
    exact ⟨⟨xx.1,yy.1⟩,xx.2,yy.2⟩
  have lo := low hz inZ (fun t ht x hx y hy => ⟨(bounds t ht x hx y hy).1.1.1,(bounds t ht x hx y hy).1.2.1⟩)
  exact guard Z S₀ hz trace_smooth inZ (fun t x y => seed_inside (φ (t,x,y)))
    (fun t x y => fixed (φ (t,x,y))) bounds E lo.1 lo.2

theorem raw_backgrounds (a b CB : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ K : Set (GramTimeJetControl.JetsT 4), IsCompact K ∧
    ∀ f : FourierSeedTube.P → Jet, Bound 5 η f → ∀ E : Lower, LowerControl a b CB E →
      ∃ g : UniformJetEvolution.Background a b (rawSeed 0) K CB,
        g.D=physical (pack (rawSeed+f)) ∧ g.E=E := by
  obtain ⟨S,hS,sub,go⟩ := backgrounds_for a b
  obtain ⟨η,hη,K,hK,run⟩ := go CB
  exact ⟨η,hη,K,hK,fun f hf E h => run f hf E (fun _ _ _ => h)⟩
/-- Direct geometric stage with a free scaling parameter s and the real
tangent/normal updates to the normalized cubic/quadratic seed. -/
theorem stage_backgrounds (a b CB : ℝ) :
    ∃ η : ℝ, 0<η ∧ ∃ K : Set (GramTimeJetControl.JetsT 4), IsCompact K ∧
    ∀ s : ℝ, |s|≤η → ∀ (u : FourierSeedTube.P→ParameterVariation.T) (v : FourierSeedTube.P→ParameterVariation.N),
    (∀ i, Bound 7 η (fun p => u p i)) → (∀ i, Bound 7 η (fun p => v p i)) →
    ∀ E : Lower, LowerControl a b CB E → ∃ g : UniformJetEvolution.Background a b (rawSeed 0) K CB,
      g.D=physical (pack (actualJet s (cubic+u) (seedNormal+v))) ∧ g.E=E := by
  obtain ⟨η,hη,K,hK,run⟩ := raw_backgrounds a b CB
  refine ⟨η,hη,K,hK,?_⟩
  intro s hs u v hu hv E low
  have e : actualJet s (cubic+u) (seedNormal+v)=rawSeed+actualJet s u v :=
    funext (actual_add s cubic u seedNormal v cubic_smooth (assemble_pi hη.le hu).smooth
      normal_smooth (assemble_pi hη.le hv).smooth)
  rw [e]; exact run _ (actual_bound 5 hη.le hs u v hu hv) E low

def series {ι : Type*} {n : ℕ} (J : Finset ι) (τ : ι → ℝ) (f : ι → Fin n → NewtonTorusSmoothing.Field)
    (p : FourierSeedTube.P) (i : Fin n) := ∑ j ∈ J, NewtonPhysicalBounds.realLift (τ j) (f j i) p

theorem series_bound {ι : Type*} {n : ℕ} (J : Finset ι) (τ : ι → ℝ) (hτ : ∀ j∈J,1≤τ j)
    (f : ι → Fin n → NewtonTorusSmoothing.Field) {η : ℝ} (i : Fin n)
    (small : ∑ j ∈ J,multiplier 7 * NewtonTorusSmoothing.normAt 10 (NewtonTorusSmoothing.smooth (τ j) (f j i))≤η) :
    Bound 7 η (fun p => series J τ f p i) := by
  have h := finite_sum J 7 _ _ (fun j hj => single_cutoff 7 (τ j) (hτ j hj) (f j i) le_rfl)
  exact ⟨h.smooth,fun k hk x => (h.size k hk x).trans small⟩

#print axioms raw_backgrounds
#print axioms stage_backgrounds
#print axioms series_bound
end
end Schlafli.FourierSeedBackground
