import Schlafli.GramCoefficientBounds
import Schlafli.GramTimeJetControl
import Schlafli.GeometricClassicalEvolution

namespace Schlafli.GeometricClassicalJetEvolution
open Set PhysicalGalerkin ThreeMovingPencil ThreeMovingGeometry GeometricFourierControl
open FrequencyGain GeometricSymbolEnergy SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitPhysical SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open DifferentiatedGalerkinLimit TorusEvolutionEnergy GramPhysicalTime
open GramPhysicalRegularity GramPhysicalPerturbation GeometricGramAngular GramTimeJetControl
open ThreePolynomialEnergy
open scoped ContDiff
noncomputable section

def lowerFamily (E : ℝ → PrincipalBridge.Torus → Mat) : Family := fun t _ => E t

/-- Classical variable-coefficient evolution with geometric jet assumptions.
The energy coercivity, symbol differences, time derivative, all Fourier
envelopes and their matrix representations are derived here. -/
theorem on_cylinder_of_jets {a b : ℝ} (hab : a < b) (z : Jet) (hz : Good z)
    (D : Family) (cd : ∀ t j i l, Continuous (fun y => D t j y i l)) (joint : JointSmooth D)
    (E : ℝ → PrincipalBridge.Torus → Mat) (ce : ∀ t i l, Continuous (fun y => E t y i l))
    (lowSmooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (lifted (lowerFamily E t)).uncurry)
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b)
    (matchA : ∀ t ∈ Icc a b, ∀ j, first hab.le A t j = realBlock (D t j) (cd t j))
    (matchB : ∀ t ∈ Icc a b, lower hab.le B t = realBlock (E t) (ce t))
    (near : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      ‖derivatives 4 (fun u => lifted (D t) u y) x-frozenJet 4 (referenceMatrices z)‖ ≤ jetRadius (referenceMatrices z) ∧
      ‖derivatives 4 (fun u => lifted (D t) x u) y-frozenJet 4 (referenceMatrices z)‖ ≤ jetRadius (referenceMatrices z))
    (K : Set (JetsT 4)) (hK : IsCompact K)
    (timeJets : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      derivativesT 4 (fun u => pairField D t u y) x ∈ K ∧
      derivativesT 4 (fun u => pairField D t x u) y ∈ K)
    (CB : ℝ) (hB : 0 ≤ CB)
    (lowJets : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      ‖derivatives 4 (fun u => lifted (lowerFamily E t) u y) x‖ ≤ CB ∧
      ‖derivatives 4 (fun u => lifted (lowerFamily E t) x u) y‖ ≤ CB) :
    -- The statement below is the physical conclusion of on_cylinder.
    ∃ M G H : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ 0 ≤ H ∧ ∀ (f : Comps → Slab a b),
    (∀ j p k, ContDiffOn ℝ Order (fun t => first hab.le A t j p k) (Icc a b)) →
    (∀ p k, ContDiffOn ℝ Order (fun t => lower hab.le B t p k) (Icc a b)) →
    (∀ p, ContDiffOn ℝ Order (fun t => src hab.le f t p) (Icc a b)) →
    ∀ (P F : ℕ → ℝ), (∀ m, 0<m → ∀ r∈Icc a b,
      DataAt m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) →
    ∃ z : SmoothGalerkinLimit.Index → Trace a b,
      let V := fun i => SmoothGalerkinLimit.field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => SmoothGalerkinLimit.field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      ∀ i (q : Mode → ℂ) (s : ℕ) (Q : ℝ), 0≤Q → (∀ k, ‖q k‖≤Q*growth k^s) →
      ∀ (t : Time a b) (x : Space), (81/1600:ℝ)*‖SmoothGalerkinLimit.field (fun k => z (i,k)) q (t,x)‖^2 ≤
        (Q*SmoothGalerkinLimitTrials.radius)^2 * DifferentiatedGalerkinTrace.bound a b (81/1600) M G H P F (s+2) t := by
  let R := referenceMatrices z
  let U := frozenJet 4 R
  let CA := jetRadius R+‖U‖
  have hCA : 0 ≤ CA := add_nonneg (radius_positive R).le (norm_nonneg _)
  have smooth (t : ℝ) : ContDiff ℝ ∞ (lifted (D t)).uncurry :=
    joint.comp (contDiff_const.prodMk contDiff_id)
  have size {u : Jets 4} (hu : ‖u-U‖ ≤ jetRadius R) : ‖u‖ ≤ CA := calc
    ‖u‖ = ‖(u-U)+U‖ := by rw [sub_add_cancel]
    _ ≤ ‖u-U‖+‖U‖ := norm_add_le _ _
    _ ≤ CA := add_le_add_right hu _
  have K₀ := isCompact_closedBall U (jetRadius R)
  have gram := periodic_gram (Icc a b) D (fun t _ => smooth t) _ K₀
    (fun t ht x hx y hy => by simpa [Metric.mem_closedBall,dist_eq_norm] using near t ht x hx y hy)
  choose C hC reg diff using gram
  have pert := periodic_perturbation (Icc a b) z D (fun t _ => smooth t) near
  have tol : 0 ≤ tolerance := div_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg (FourierSchur.latticeWeight_nonneg 4))))
  have regB (t : ℝ) (ht : t ∈ Icc a b) : EntryFour (lower hab.le B t) CB := by
    rw [matchB t ht]
    exact GramCoefficientBounds.raw_entries (lowerFamily E) t (lowSmooth t ht) 0 (ce t) CB (lowJets t ht)
  let Ft := fun t p d x y => timeEntry D z p (t,d,x,y)
  apply GeometricClassicalEvolution.on_cylinder hab z hz D cd A B matchA CA CB hCA hB
    (fun t ht j => GramCoefficientBounds.raw_entries D t (smooth t) j (cd t j) CA (fun x hx y hy =>
      ⟨size (near t ht x hx y hy).1,size (near t ht x hx y hy).2⟩))
    regB
    (fun _ => tolerance) C C (fun _ => tol) hC hC pert.2.1
    _ (fun t ht p k => pert.2.2 t ht p _ (GeometricFourierPencil.unit_direction _))
    (fun t ht p d hd => reg p t ht d hd) (fun t ht p d e hd he => diff p t ht d hd e he) Ft (uniformCost K)
    (fun p => (abs_nonneg _).trans (le_max_left _ _))
    (fun t ht p k => (uniform_time K hK p D joint z t a b ht (timeJets t ht) _
      (GeometricFourierPencil.unit_direction _)).2)
    (fun i k => (time_forms D joint z a b i).1 (GeometricFourierControl.w k))
    (fun t _ i k x _ y _ => ((time_forms D joint z a b i).2.2 t _ x y).hasDerivWithinAt)
  intro t p k
  have s : ContDiff ℝ ∞ (gramEntry (D t) p (GeometricFourierControl.w k)).uncurry := by
    apply smooth_entry ((lifted (D t)).uncurry) (fun _ => GeometricFourierControl.w k) ∞ _ contDiff_const
    intro c i j
    exact (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ c).comp (smooth t)))
  exact s.continuous.sub continuous_const

#print axioms on_cylinder_of_jets
end
end Schlafli.GeometricClassicalJetEvolution
