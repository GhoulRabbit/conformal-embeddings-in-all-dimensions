import Schlafli.GeometricClassicalJetEvolution

namespace Schlafli.UniformJetEvolution
open Set PhysicalGalerkin ThreeMovingPencil ThreeMovingGeometry GeometricFourierControl
open FrequencyGain GeometricSymbolEnergy SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitPhysical SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open DifferentiatedGalerkinLimit TorusEvolutionEnergy GramPhysicalTime
open GramPhysicalRegularity GramPhysicalPerturbation GeometricGramAngular GramTimeJetControl
open GeometricClassicalJetEvolution ThreePolynomialEnergy FourierCoupling FiniteHilbertEnergy
open GeometricTimeEnergy DifferentiatedGalerkinClosed ActualTorusStability PhysicalCutoffSequence
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000

abbrev Slice := Fin 2 → PrincipalBridge.Torus → Mat

def Close (R : Matrices) (D : Slice) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    ‖derivatives 4 (fun u => lifted D u y) x - frozenJet 4 R‖ ≤ jetRadius R ∧
    ‖derivatives 4 (fun u => lifted D x u) y - frozenJet 4 R‖ ≤ jetRadius R

/-- Every field in the class obeys the same real coefficient and mixed-jet bounds. -/
structure Background (a b : ℝ) (z : Jet) (K : Set (JetsT 4)) (CB : ℝ) where
  D : Family
  cd : ∀ t j i l, Continuous (fun y => D t j y i l)
  joint : JointSmooth D
  close : ∀ t ∈ Icc a b, Close (referenceMatrices z) (D t)
  timeJets : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    derivativesT 4 (fun u => pairField D t u y) x ∈ K ∧ derivativesT 4 (fun u => pairField D t x u) y ∈ K
  E : ℝ → PrincipalBridge.Torus → Mat
  ce : ∀ t i l, Continuous (fun y => E t y i l)
  lowSmooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (lifted (lowerFamily E t)).uncurry
  lowJets : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    ‖derivatives 4 (fun u => lifted (lowerFamily E t) u y) x‖ ≤ CB ∧
    ‖derivatives 4 (fun u => lifted (lowerFamily E t) x u) y‖ ≤ CB

private theorem common_gram (R : Matrices) :
    ∃ C : GeometricFourierControl.Index → ℝ, (∀ p, 0 ≤ C p) ∧
    ∀ (D : Slice), ContDiff ℝ ∞ (lifted D).uncurry → Close R D →
      (∀ p d, d ∈ directions → PeriodicFour (gramEntry D p d) (C p)) ∧
      (∀ p d e, d ∈ directions → e ∈ directions →
        PeriodicFour (fun x y => gramEntry D p d x y-gramEntry D p e x y) (C p*‖d-e‖)) := by
  let S : Set Slice := {D | ContDiff ℝ ∞ (lifted D).uncurry ∧ Close R D}
  have gram := periodic_gram S id (fun _ h => h.1) (Metric.closedBall (frozenJet 4 R) (jetRadius R))
    (isCompact_closedBall _ _) (fun D h x hx y hy => by
      simpa [Metric.mem_closedBall,dist_eq_norm] using h.2 x hx y hy)
  choose C hc reg diff using gram
  exact ⟨C,hc,fun D hs hn => ⟨fun p => reg p D ⟨hs,hn⟩,
    fun p d e hd he => diff p D ⟨hs,hn⟩ d hd e he⟩⟩

def ft (D : Family) (z : Jet) (t : ℝ) (p : GeometricFourierControl.Index)
    (d : Direction) (x y : ℝ) := timeEntry D z p (t,d,x,y)

/-- The existential constants precede every possible time-dependent
background, not only the Galerkin cutoff and forcing. -/
theorem uniform_forms {a b : ℝ} (_hab : a < b) (z : Jet) (hz : Good z)
    (K : Set (JetsT 4)) (hK : IsCompact K) (CB : ℝ) (hB : 0 ≤ CB) :
    ∃ M G H : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ 0 ≤ H ∧ ∀ (g : Background a b z K CB) (n : ℕ),
      Forms (a:=a) (b:=b) (window n)
        (fun t => geometricField z w unitOp (perturb (g.D t) z))
        (fun t => CutoffCommutator.symCell (fun d k => symbolCoeff unitOp (ft g.D z t) d (w k)))
        (multiplier n) (fun t j => realBlock (g.D t j) (g.cd t j)) (fun t => realBlock (g.E t) (g.ce t))
        (81/1600) M G H := by
  let R := referenceMatrices z
  let U := frozenJet 4 R
  let CA := jetRadius R+‖U‖
  have hCA : 0 ≤ CA := add_nonneg (radius_positive R).le (norm_nonneg _)
  obtain ⟨C,hc,gram⟩ := common_gram R
  have tol : 0 ≤ tolerance := div_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg (FourierSchur.latticeWeight_nonneg 4))))
  have hu (k : Freq) : w k ∈ directions := GeometricFourierPencil.unit_direction _
  obtain ⟨M,hM,coerc⟩ := uniform_fields z hz w hu unitOp (fun _ => tolerance) (fun _ => tol) threshold
  let r := ∑' d, FourierSchur.latticeWeight 3 d
  let c := ∑ i, C i*‖unitOp i‖
  let l := ∑ i, (4*C i)*‖unitOp i‖
  let v := envelope c l
  let m := (8*principalSize CA*r)*(∑' d, v d)
  let G := (∑ i, uniformCost K i*‖unitOp i‖)*radius4
  let H := m+2*(4*c*r)*((2*principalSize CA)*r)+M*(1+((‖PhysicalGeneratorBridge.assemble‖*CB)*radius4)^2)
  have hT (i) : 0 ≤ uniformCost K i := (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ r := tsum_nonneg (FourierSchur.latticeWeight_nonneg 3)
  have hc' : 0 ≤ c := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (norm_nonneg _)
  have hl' : 0 ≤ l := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hc i)) (norm_nonneg _)
  have hPa : 0 ≤ principalSize CA := mul_nonneg (show 0 ≤ 2*Real.pi by positivity)
    (mul_nonneg (norm_nonneg PhysicalGeneratorBridge.assemble) hCA)
  have hv : 0 ≤ ∑' d, v d := tsum_nonneg fun d => mul_nonneg
    (mul_nonneg (by norm_num) (add_nonneg hc' hl')) (FourierSchur.latticeWeight_nonneg 3 d)
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPa) hr) hv
  have hG : 0 ≤ G := mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hT i) (norm_nonneg _))
    (tsum_nonneg (FourierSchur.latticeWeight_nonneg 4))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨M,G,H,hM,hG,hH,?_⟩
  intro g n
  let A := fun t j => realBlock (g.D t j) (g.cd t j)
  let B := fun t => realBlock (g.E t) (g.ce t)
  let F := fun t => perturb (g.D t) z
  have smooth (t : ℝ) : ContDiff ℝ ∞ (lifted (g.D t)).uncurry :=
    g.joint.comp (contDiff_const.prodMk contDiff_id)
  have size {u : Jets 4} (h : ‖u-U‖ ≤ jetRadius R) : ‖u‖ ≤ CA := calc
    ‖u‖ = ‖(u-U)+U‖ := by rw [sub_add_cancel]
    _ ≤ ‖u-U‖+‖U‖ := norm_add_le _ _
    _ ≤ CA := add_le_add_right h _
  have aReg (t) (ht : t ∈ Icc a b) (j) : EntryFour (A t j) CA :=
    GramCoefficientBounds.raw_entries g.D t (smooth t) j (g.cd t j) CA (fun x hx y hy =>
      ⟨size (g.close t ht x hx y hy).1,size (g.close t ht x hx y hy).2⟩)
  have bReg (t) (ht : t ∈ Icc a b) : EntryFour (B t) CB :=
    GramCoefficientBounds.raw_entries (lowerFamily g.E) t (g.lowSmooth t ht) 0 (g.ce t) CB (g.lowJets t ht)
  have pert := (periodic_perturbation (Icc a b) z g.D (fun t _ => smooth t) g.close).2.2
  have reg (t) (ht : t ∈ Icc a b) (i k) : PeriodicFour (F t i (w k)) tolerance :=
    pert t ht i _ (hu k)
  let ctrl := of_reference (Icc a b) z A B g.D (fun t _ j => field_realBlock (g.D t j) (g.cd t j))
    CA CB hCA hB aReg bReg (fun _ => tolerance) C C hc hc reg
    (fun t ht => (gram _ (smooth t) (g.close t ht)).1) (fun t ht => (gram _ (smooth t) (g.close t ht)).2)
  have cont (t i k) : Continuous (F t i (w k)).uncurry := by
    have s : ContDiff ℝ ∞ (gramEntry (g.D t) i (w k)).uncurry := by
      apply smooth_entry ((lifted (g.D t)).uncurry) (fun _ => w k) ∞ _ contDiff_const
      intro c₁ p q
      exact (contDiff_apply ℝ ℝ q).comp ((contDiff_apply ℝ _ p).comp ((contDiff_apply ℝ _ c₁).comp (smooth t)))
    exact s.continuous.sub continuous_const
  have regt (t) (ht : t ∈ Icc a b) (i k) := (uniform_time K hK i g.D g.joint z t a b ht (g.timeJets t ht)
    (w k) (hu k)).2
  have dt (t : ℝ) (ht : t ∈ Icc a b) := field_time z w unitOp F (ft g.D z t) (uniformCost K) hT cont (regt t ht)
    (fun i k => JointTimeDerivative.square (fun r => F r i (w k)) (fun r => ft g.D z r i (w k))
      (fun r => cont r i k) ((time_forms g.D g.joint z a b i).1 (w k))
      (fun r _ x _ y _ => ((time_forms g.D g.joint z a b i).2.2 r _ x y).hasDerivWithinAt) t ht)
  refine ⟨fun t ht u => (coerc (F t) (reg t ht) _ (blocks u)).1,
    fun t ht u => (coerc (F t) (reg t ht) _ u).2, fun t ht u => (dt t ht).2 _ (blocks u),
    ?_,fun t ht i _ j _ => (dt t ht).1 i j⟩
  intro t ht y
  have e := actual_rate (window n) (one_le_N n) (off_lattice n) z w unitOp (F t) (A t) (B t) y
    (ctrl.symbolBound t ht) (ctrl.symbolSum t ht) (ctrl.coeffSum t ht) (ctrl.cancellation t ht)
    ctrl.posH ctrl.posA ctrl.posB hM (ctrl.decayH t ht) (ctrl.decayA t ht) (ctrl.decayB t ht)
    (fun u => (coerc (F t) (reg t ht) (positions (window n)) u).2)
  have masspos : 0 ≤ GalerkinCoercivity.mass (positions (window n)) (blocks y) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact e.trans (mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add_right (ctrl.masses t ht) _) _) masspos)

/-- The classical solution uses common growth constants for all
backgrounds and all right hand sides of the stated class. -/
theorem uniform_classical {a b : ℝ} (hab : a < b) (z : Jet) (hz : Good z)
    (K : Set (JetsT 4)) (hK : IsCompact K) (CB : ℝ) (hB : 0 ≤ CB) :
    ∃ M G H : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ 0 ≤ H ∧ ∀ (g : Background a b z K CB)
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b),
    (∀ t ∈ Icc a b, ∀ j, first hab.le A t j = realBlock (g.D t j) (g.cd t j)) →
    (∀ t ∈ Icc a b, lower hab.le B t = realBlock (g.E t) (g.ce t)) →
    ∀ (f : Comps → Slab a b),
    (∀ j p k, ContDiffOn ℝ Order (fun t => first hab.le A t j p k) (Icc a b)) →
    (∀ p k, ContDiffOn ℝ Order (fun t => lower hab.le B t p k) (Icc a b)) →
    (∀ p, ContDiffOn ℝ Order (fun t => src hab.le f t p) (Icc a b)) →
    ∀ (P F : ℕ → ℝ), (∀ m, 0<m → ∀ r∈Icc a b,
      DataAt m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) →
    ∃ u : SmoothGalerkinLimit.Index → Trace a b,
      let V := fun i => SmoothGalerkinLimit.field (fun k => u (i,k)) (fun _ => 1)
      let D := fun j i => SmoothGalerkinLimit.field (fun k => u (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      ∀ i (q : Mode → ℂ) (s : ℕ) (Q : ℝ), 0≤Q → (∀ k, ‖q k‖≤Q*growth k^s) →
      ∀ (t : Time a b) (x : Space), (81/1600:ℝ)*‖SmoothGalerkinLimit.field (fun k => u (i,k)) q (t,x)‖^2 ≤
        (Q*SmoothGalerkinLimitTrials.radius)^2 * DifferentiatedGalerkinTrace.bound a b (81/1600) M G H P F (s+2) t := by
  obtain ⟨M,G,H,hM,hG,hH,fs⟩ := uniform_forms hab z hz K hK CB hB
  refine ⟨M,G,H,hM,hG,hH,?_⟩
  intro g A B ma mb f af bf ff P F data
  apply physical_solution hab window multiplier PhysicalCutoffSequence.bounded PhysicalCutoffSequence.off
    PhysicalCutoffSequence.approx A B f af bf ff
    (fun _ t => geometricField z w unitOp (perturb (g.D t) z))
    (fun _ t => CutoffCommutator.symCell (fun d k => symbolCoeff unitOp (ft g.D z t) d (w k)))
    (by norm_num) hM hG hH ?_ P F data
  intro n
  have forms := fs g n
  refine ⟨forms.coercive,forms.bounded,forms.time,?_,forms.derivative⟩
  intro t ht v
  simpa only [show first hab.le A t = _ from funext (ma t ht),mb t ht] using forms.principal t ht v

#print axioms uniform_forms
#print axioms uniform_classical
end
end Schlafli.UniformJetEvolution
