import Schlafli.NewtonStageCoefficientGrowth
import Schlafli.GeometricJetForcing
import Schlafli.NewtonChartPullback

namespace Schlafli.NewtonPhysicalCoefficientEstimates
open NewtonStageCoefficientGrowth FourierSeedTube MovingCoefficientJetGuard MovingMetricIdentity
open ThreeMovingPencil GramPhysicalPerturbation GeometricGramAngular FourierLowerGuard NewtonSourceProducts
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time ThreeMovingPencil.safeInv MovingEvolution.mix

private theorem dets (q : Bundle) (h : q∈domain) :
    2<(pivot q.1).det ∧ 4<(time q.1).det :=
  interior_subset (s:={z : Jet | 2 < (pivot z).det ∧ 4 < (time z).det}) h.1

def mainMatrix (q : Bundle) := referenceMatrices q.1
def lowMatrix (q : Bundle) := lowerMatrix q.1
private theorem main_smooth : ContDiffOn ℝ ∞ mainMatrix domain := by
  intro q h
  have first (v : Jet) (hv : v ∈ Ω) := interior_subset (s:={z : Jet | 2 < (pivot z).det ∧ 4 < (time z).det}) hv
  exact ((matrix_smooth_at (Ω:=Ω) isOpen_interior (fun x hx => (first x hx).1) (fun x hx => (first x hx).2) q.1 h.1).comp q contDiffAt_fst).contDiffWithinAt
private theorem low_smooth : ContDiffOn ℝ ∞ lowMatrix domain :=
  lower_smooth.comp contDiffOn_fst (fun _ h => h.1)

/-- Every actual sample (possibly drawn from a different Newton sequence)
has the same j-th polynomial constant for each of the true principal and
lower matrices; forcing inherits the scale of the true raw entries. -/
theorem all_coefficients :
    ∃ η : ℝ, 0<η ∧
    (∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (i : Sample η) x, x∈input →
      ‖iteratedFDeriv ℝ j (mainMatrix ∘ i.Z) x‖≤C*i.scale^j ∧
      ‖iteratedFDeriv ℝ j (lowMatrix ∘ i.Z) x‖≤C*i.scale^j) ∧
    ∀ {D : Set FourierSeedTube.P}, IsOpen D → D⊆input → ∀ (h : Sample η → ℝ), (∀ i,0≤h i) →
    ∀ E : Sample η → FourierSeedTube.P → MovingEvolution.J3, ∀ k : ℕ,
    (∀ p q, Bounds Sample.scale h D k (fun i x => E i x p q)) → ∀ l : Fin 3,
    Bounds Sample.scale h D k (fun i x => RealCauchyRightInverse.source (i.Z x).1
      (fun p q => E i x p q/(2*GeometricJetForcing.alpha (i.Z x))) l) := by
  obtain ⟨η,hη,K,comp,incl,sm,into,grow⟩ := uniform_raw
  have ht (i : Sample η) : 0 ≤ i.scale := zero_le_one.trans (i.ht i.n)
  have A := NewtonGuardedComposition.composition Sample.scale ht Sample.Z input K domain comp domain_open incl mainMatrix main_smooth sm into grow
  have B := NewtonGuardedComposition.composition Sample.scale ht Sample.Z input K domain comp domain_open incl lowMatrix low_smooth sm into grow
  refine ⟨η,hη,?_,?_⟩
  · intro j
    obtain ⟨a,ha,ba⟩ := A j
    obtain ⟨b,hb,bb⟩ := B j
    exact ⟨max a b,ha.trans (le_max_left _ _),fun i x hx => ⟨(ba i x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (ht i) _)),
      (bb i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (ht i) _))⟩⟩
  · intro D op sub h hh E k e l
    exact GeometricJetForcing.real_forcing D op Sample.scale h ht hh Sample.Z E K domain comp domain_open incl
      (fun q hq => (dets q hq).1) (fun q hq => (dets q hq).2) (fun _ hq => hq.2) sm
      (fun i x hx => into i x (sub hx)) (fun j => by
        obtain ⟨C,hC,b⟩ := grow j; exact ⟨C,hC,fun i x hx => b i x (sub hx)⟩) k e l

def spatialEntry (d : Fin 2) (k l : Fin 3) (q : Bundle) := mainMatrix q d k l
def lowerEntry (k l : Fin 3) (q : Bundle) := lowMatrix q 0 k l

private theorem entry_smooth (F : Bundle → Matrices) (h : ContDiffOn ℝ ∞ F domain)
    (d : Fin 2) (k l : Fin 3) : ContDiffOn ℝ ∞ (fun q => F q d k l) domain :=
  (contDiff_apply ℝ ℝ l).comp_contDiffOn ((contDiff_apply ℝ _ k).comp_contDiffOn ((contDiff_apply ℝ _ d).comp_contDiffOn h))

/-- After pulling the physical entries through the same bounded chart used
by the right inverse, spatial, lower and forcing terms retain their scales. -/
theorem periodic_coefficients :
    ∃ η : ℝ, 0<η ∧ ∀ a b : ℝ, ∀ k : ℕ,
    (∀ d i j, Bounds Sample.scale (fun _ : Sample η => 1) (cylinder a b) k
      (fun n => (spatialEntry d i j ∘ n.Z) ∘ FourierChartJets.φ)) ∧
    (∀ i j, Bounds Sample.scale (fun _ : Sample η => 1) (cylinder a b) k
      (fun n => (lowerEntry i j ∘ n.Z) ∘ FourierChartJets.φ)) ∧
    ∀ (h : Sample η → ℝ), (∀ i,0≤h i) → ∀ E : Sample η → FourierSeedTube.P → MovingEvolution.J3,
    (∀ p q, Bounds Sample.scale h (Metric.ball 0 1) k (fun i x => E i x p q)) → ∀ l : Fin 3,
    Bounds Sample.scale h (cylinder a b) k
      (fun i => (fun x => RealCauchyRightInverse.source (i.Z x).1 (fun p q => E i x p q /
        (2*GeometricJetForcing.alpha (i.Z x))) l) ∘ FourierChartJets.φ) := by
  obtain ⟨η,hη,K,comp,incl,sm,into,grow⟩ := uniform_raw
  have ht (i : Sample η) : 0 ≤ i.scale := zero_le_one.trans (i.ht i.n)
  let D := Metric.ball (0 : FourierSeedTube.P) 1
  have sub : D⊆input := Metric.ball_subset_closedBall
  refine ⟨η,hη,?_⟩
  intro a b k
  have field (g : Bundle→ℝ) (hg : ContDiffOn ℝ ∞ g domain) :
      Bounds Sample.scale (fun _ : Sample η => 1) (cylinder a b) k
      (fun i => (g ∘ i.Z) ∘ FourierChartJets.φ) := by
    apply NewtonChartPullback.periodic_pull _ (cylinder_compact _ _) (fun i => i.ht i.n) (fun _ => zero_le_one)
    refine ⟨fun i => hg.comp (sm i).contDiffOn (fun x hx => incl (into i x (sub hx))),?_⟩
    intro j _
    obtain ⟨C,hC,bd⟩ := NewtonGuardedComposition.composition Sample.scale ht Sample.Z input K domain comp
      domain_open incl g hg sm into grow j
    exact ⟨C,hC,fun i x hx => by simpa only [mul_one] using bd i x (sub hx)⟩
  refine ⟨fun d u v => field _ (entry_smooth _ main_smooth d u v),fun u v => field _ (entry_smooth _ low_smooth 0 u v),?_⟩
  intro h hh E e l
  apply NewtonChartPullback.periodic_pull _ (cylinder_compact _ _) (fun i => i.ht i.n) hh
  exact GeometricJetForcing.real_forcing D Metric.isOpen_ball Sample.scale h ht hh Sample.Z E K domain comp domain_open incl
    (fun q hq => (dets q hq).1) (fun q hq => (dets q hq).2) (fun _ hq => hq.2) sm
    (fun i x hx => into i x (sub hx)) (fun j => by
      obtain ⟨C,hC,bd⟩ := grow j; exact ⟨C,hC,fun i x hx => bd i x (sub hx)⟩) k e l

#print axioms periodic_coefficients
#print axioms all_coefficients
end
end Schlafli.NewtonPhysicalCoefficientEstimates
