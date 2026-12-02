import Schlafli.FourierChartJets
import Schlafli.MovingSeedJet
import Mathlib.Topology.MetricSpace.Thickening

namespace Schlafli.FourierSeedTube
open FourierChartJets ChartDirectionEstimate FourierRawJetBounds MovingCoefficientJetGuard MovingMixedCoefficient
open ThreeMovingPencil MovingMetricIdentity ThreePolynomialSeed ThreeParameterMap
open scoped ContDiff Schlafli.MovingCoefficientJetGuard Topology
noncomputable section
local instance matProper : ProperSpace ThreePolynomialEnergy.Mat :=
  inferInstanceAs (ProperSpace (Fin 3 → Fin 3 → ℝ))
local instance jetProper : ProperSpace Jet := by
  unfold Jet
  infer_instance
local instance mixedProper : ProperSpace MixedRaw := inferInstanceAs (ProperSpace (Jet × Jet))
abbrev P := NewtonPhysicalBounds.P
def rawSeed : P → Jet := actualJet 0 cubic seedNormal

theorem actual_smooth (s : ℝ) (u : P → ParameterVariation.T) (v : P → ParameterVariation.N)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (actualJet s u v) := by
  have df {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → E) (hf : ContDiff ℝ ∞ f) (i : ThreeMovingPencil.I) :
      ContDiff ℝ ∞ (d f i) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  apply ContDiff.prodMk contDiff_const
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr; intro a
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro k
    fin_cases a
    · exact (contDiff_apply ℝ _ k).comp (df u hu i)
    · fin_cases k
      · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp (df v hv i)
      · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (df v hv i)
      · exact contDiff_const
  · apply contDiff_pi.mpr; intro a
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    apply contDiff_pi.mpr; intro k
    fin_cases a
    · exact (contDiff_apply ℝ _ k).comp (df _ (df u hu j) i)
    · fin_cases k
      · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp (df _ (df v hv j) i)
      · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (df _ (df v hv j) i)
      · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (df _ (df v hv j) i)

theorem seed_smooth : ContDiff ℝ ∞ rawSeed := actual_smooth 0 _ _ cubic_smooth normal_smooth
def Ω : Set Jet := interior {z | 2 < (pivot z).det ∧ 4 < (time z).det}
theorem seed_inside (p : P) : rawSeed p ∈ Ω := by
  obtain ⟨v,t,h⟩ := MovingSeedJet.seed_matches p
  change actualJet 0 cubic seedNormal p ∈ _
  rw [h]; apply mem_interior_iff_mem_nhds.mpr
  exact (ThreeMovingPencil.chart v t).mono (fun _ hz => ⟨hz.1,hz.2.1⟩)
theorem fixed (p : P) : GramPhysicalPerturbation.referenceMatrices (rawSeed p) = GramPhysicalPerturbation.referenceMatrices (rawSeed 0) := by
  obtain ⟨v,t,h⟩ := MovingSeedJet.seed_matches p
  obtain ⟨u,r,g⟩ := MovingSeedJet.seed_matches 0
  unfold rawSeed; rw [h,g]; exact seed_reference_fixed _ _ _ _

def cylinder (a b : ℝ) : Set Cyl := Set.Icc a b ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
theorem cylinder_compact (a b : ℝ) : IsCompact (cylinder a b) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

abbrev S₀ := pack rawSeed
def trace := lift S₀
theorem trace_eq : trace = rawSeed ∘ φ := lift_pack _
theorem trace_smooth : ContDiff ℝ ∞ trace := trace_eq ▸ seed_smooth.comp PeriodicBallChart.physical_smooth

def anchors {E : Type*} (op : Cyl → Cyl → E) (K : Set Cyl) : Set E := (op xaxis '' K) ∪ (op yaxis '' K)
private theorem anchors_compact {E : Type*} [TopologicalSpace E] (op : Cyl → Cyl → E)
    (h : ∀ d, Continuous (op d)) {K : Set Cyl} (hk : IsCompact K) : IsCompact (anchors op K) :=
  (hk.image (h _)).union (hk.image (h _))

theorem common_sets (a b : ℝ) : ∃ θ : ℝ, 0 < θ ∧
    ∃ S : Set (Raw 4), IsCompact S ∧ (∀ U ∈ S,U 0∈Ω) ∧
    ∃ T : Set (RawList 4), IsCompact T ∧ (∀ U ∈ T,(U 0).1∈Ω) ∧
    (∀ x : P, ‖x‖≤1/3 → ∀ z : Jet, ‖z-rawSeed x‖≤θ → z∈Ω) ∧
    ∀ p ∈ cylinder a b, ∀ d ∈ ({xaxis,yaxis} : Set Cyl),
      (∀ U : Raw 4, ‖U-axis trace d p‖≤θ → U∈S) ∧
      (∀ V : RawList 4, ‖V-both trace d p‖≤θ → V∈T) := by
  let A := rawSeed '' Metric.closedBall (0:P) (1/3)
  have hA : IsCompact A := (isCompact_closedBall _ _).image seed_smooth.continuous
  obtain ⟨r,hr,subr⟩ := hA.exists_cthickening_subset_open isOpen_interior (fun _ ⟨x,_,e⟩ => e ▸ seed_inside x)
  let S := anchors (axis trace) (cylinder a b)
  let T := anchors (both trace) (cylinder a b)
  have hS : IsCompact S := anchors_compact _ (axis_cont _ trace_smooth) (cylinder_compact a b)
  have hT : IsCompact T := anchors_compact _ (both_cont _ trace_smooth) (cylinder_compact a b)
  have hsi : S ⊆ (fun U : Raw 4 => U 0) ⁻¹' Ω := by
    rintro _ (⟨p,_,rfl⟩ | ⟨p,_,rfl⟩) <;> simpa [axis_zero,Set.mem_preimage] using seed_inside (φ p)
  have hti : T ⊆ (fun U : RawList 4 => (U 0).1) ⁻¹' Ω := by
    rintro _ (⟨p,_,rfl⟩ | ⟨p,_,rfl⟩) <;> simpa [both_zero,Set.mem_preimage] using seed_inside (φ p)
  obtain ⟨s,hs,subs⟩ := hS.exists_cthickening_subset_open (isOpen_interior.preimage (continuous_apply _)) hsi
  obtain ⟨t,ht,subt⟩ := hT.exists_cthickening_subset_open (isOpen_interior.preimage (continuous_fst.comp (continuous_apply _))) hti
  refine ⟨min r (min s t), lt_min hr (lt_min hs ht),Metric.cthickening s S,hS.cthickening,fun _ h => subs h,
    Metric.cthickening t T,hT.cthickening,fun _ h => subt h,?_,?_⟩
  · intro x hx z hz
    exact subr (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨x,by simpa [Metric.mem_closedBall] using hx,rfl⟩
      (by simpa only [dist_eq_norm] using hz.trans (min_le_left _ _)))
  · intro p hp d hd
    have aS : axis trace d p∈S := by rcases hd with (rfl|hd); exact Or.inl ⟨_,hp,rfl⟩; cases hd; exact Or.inr ⟨_,hp,rfl⟩
    have aT : both trace d p∈T := by rcases hd with (rfl|hd); exact Or.inl ⟨_,hp,rfl⟩; cases hd; exact Or.inr ⟨_,hp,rfl⟩
    constructor
    · intro U h
      apply Metric.mem_cthickening_of_dist_le _ _ _ _ aS
      rw [dist_eq_norm]; exact h.trans ((min_le_right _ _).trans (min_le_left _ _))
    · intro V h
      apply Metric.mem_cthickening_of_dist_le _ _ _ _ aT
      rw [dist_eq_norm]; exact h.trans ((min_le_right _ _).trans (min_le_right _ _))
#print axioms common_sets
end
end Schlafli.FourierSeedTube
