import Schlafli.GramPhysicalRegularity

namespace Schlafli.GramPhysicalPerturbation
open GeometricGramAngular GramPhysicalRegularity GeometricFourierControl GeometricSymbolEnergy
open GeometricFourierPencil FrequencyGain ThreeMovingPencil ThreeMovingGeometry ThreePolynomialEnergy
open scoped ContDiff
noncomputable section

/-- The two physical coefficient matrices of the frozen pencil. -/
def referenceMatrices (z : Jet) : Matrices := ![normalized z (1,0),normalized z (0,1)]

theorem reference_combined (z : Jet) (d : Direction) :
    combined (referenceMatrices z) d = normalized z d := by
  have lin : raw z ![d.1,d.2,-d.1-d.2] =
      d.1 • raw z ![1,0,-1] + d.2 • raw z ![0,1,-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [raw,offTwice,Matrix.smul_apply,smul_eq_mul] <;> ring
  change d.1 • (-(safeInv (time z)*raw z ![1,0,-1-0])) +
      d.2 • (-(safeInv (time z)*raw z ![0,1,-0-1])) =
      -(safeInv (time z)*raw z ![d.1,d.2,-d.1-d.2])
  rw [lin,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,neg_add,smul_neg,smul_neg]
  norm_num

@[simp] theorem reference_entry (z : Jet) (d : Direction) (p : Index) :
    entry (referenceMatrices z) d p.1 p.2 = refEntry z p d := by
  simp only [entry, refEntry, reference_combined]

def frozenJet (n : ℕ) (R : Matrices) := derivatives n (fun _ => R) 0

theorem const_jet (n : ℕ) (R : Matrices) (t : ℝ) :
    derivatives n (fun _ => R) t = frozenJet n R := by
  have zero (k : ℕ) : iteratedDeriv k (fun _ : ℝ => (0 : Matrices)) = (fun _ => 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ,ih]; ext x; simp
  ext s a i j
  cases h : s.val with
  | zero => simp [derivatives,frozenJet,h]
  | succ m => simp [derivatives,frozenJet,h,iteratedDeriv_succ',zero]

def slope (n : ℕ) (R : Matrices) (p : Index) : ℝ :=
  sSup ((fun v : Jets n × Direction =>
    ‖fderiv ℝ (fun U => jetEntry p.1 p.2 n U v.2) v.1‖) ''
      (Metric.closedBall (frozenJet n R) 1 ×ˢ Metric.closedBall (0 : Direction) 1))

private theorem value_lipschitz (n : ℕ) (R : Matrices) (p : Index) (U : Jets n)
    (hu : ‖U-frozenJet n R‖ ≤ 1) (d : Direction) (hd : d ∈ Metric.closedBall (0 : Direction) 1) :
    ‖jetEntry p.1 p.2 n U d-jetEntry p.1 p.2 n (frozenJet n R) d‖ ≤
      slope n R p * ‖U-frozenJet n R‖ := by
  let Q (v : Jets n × Direction) (V : Jets n) := jetEntry p.1 p.2 n V v.2
  have smooth : ContDiff ℝ ∞ Q.uncurry :=
    (smooth_jet_entry p.1 p.2 n).comp (contDiff_snd.prodMk contDiff_fst.snd)
  have cont : Continuous (fun v : Jets n × Direction => ‖fderiv ℝ (Q v) v.1‖) :=
    (Continuous.fderiv smooth continuous_fst (by simp)).norm
  have K := (isCompact_closedBall (frozenJet n R) 1).prod (isCompact_closedBall (0 : Direction) 1)
  have bound := (K.image cont).bddAbove
  apply (convex_closedBall (frozenJet n R) 1).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=fun V => jetEntry p.1 p.2 n V d)
  · intro V _
    exact ((smooth_jet_entry p.1 p.2 n).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) V
  · intro V hV
    exact le_csSup bound ⟨(V,d),⟨hV,hd⟩,rfl⟩
  · exact Metric.mem_closedBall_self (by norm_num)
  · simpa [Metric.mem_closedBall,dist_eq_norm] using hu

def energyWeight : ℝ := (∑ p : Index, ‖unitOp p‖) * radius4
def tolerance : ℝ := (81 / 1600) / (1 + energyWeight)
def slopeBound (R : Matrices) : ℝ := 1 + ∑ p : Index, (|slope 0 R p| + |slope 4 R p|)
def jetRadius (R : Matrices) : ℝ := min 1 (tolerance / slopeBound R)

private theorem weight_nonneg : 0 ≤ energyWeight := mul_nonneg
  (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg (FourierSchur.latticeWeight_nonneg 4))
private theorem tolerance_pos : 0 < tolerance := by
  exact div_pos (by norm_num) (by linarith [weight_nonneg])
private theorem slope_pos (R : Matrices) : 0 < slopeBound R := by
  unfold slopeBound; positivity

theorem radius_positive (R : Matrices) : 0 < jetRadius R :=
  lt_min zero_lt_one (div_pos tolerance_pos (slope_pos R))

theorem threshold : (∑ p : Index, tolerance * ‖unitOp p‖)*radius4 ≤ 81/1600 := by
  rw [← Finset.mul_sum,mul_assoc]
  change tolerance * energyWeight ≤ _
  have he : tolerance * (1+energyWeight) = 81/1600 :=
    div_mul_cancel₀ _ (by linarith [weight_nonneg])
  linarith [tolerance_pos]

private theorem slope_le (n : ℕ) (hn : n=0 ∨ n=4) (R : Matrices) (p : Index) :
    slope n R p ≤ slopeBound R := by
  have one := Finset.single_le_sum (fun (q : Index) _ => add_nonneg (abs_nonneg (slope 0 R q))
    (abs_nonneg (slope 4 R q))) (Finset.mem_univ p)
  unfold slopeBound
  rcases hn with rfl|rfl <;> linarith [abs_nonneg (slope 0 R p),abs_nonneg (slope 4 R p),
    le_abs_self (slope 0 R p),le_abs_self (slope 4 R p)]

private theorem slice_bound (z : Jet) (p : Index) (d : Direction)
    (hd : d ∈ Metric.closedBall (0 : Direction) 1) (A : ℝ → Matrices) (hA : ContDiff ℝ ∞ A)
    (t : ℝ) (n : ℕ) (hn : n=0 ∨ n=4)
    (small : ‖derivatives n A t-frozenJet n (referenceMatrices z)‖ ≤ jetRadius (referenceMatrices z)) :
    ‖iteratedDeriv n (fun u => entry (A u) d p.1 p.2-refEntry z p d) t‖ ≤ tolerance := by
  let R := referenceMatrices z
  have mono : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤)
  have hE : ContDiff ℝ n (fun u => entry (A u) d p.1 p.2) := by
    apply smooth_entry A (fun _ => d) n _ contDiff_const
    intro a b c
    exact (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp (hA.of_le mono)))
  rw [←reference_entry]
  change ‖iteratedDeriv n ((fun u => entry (A u) d p.1 p.2)-(fun _ => entry R d p.1 p.2)) t‖ ≤ _
  rw [iteratedDeriv_sub hE.contDiffAt contDiffAt_const,←jetEntry_eq_derivative _ _ _ A hA,
    ←jetEntry_eq_derivative p.1 p.2 n (fun _ => R) contDiff_const, const_jet]
  exact (value_lipschitz n R p _ (small.trans (min_le_left _ _)) d hd).trans
    ((mul_le_mul_of_nonneg_right (slope_le n hn R p) (norm_nonneg _)).trans <|
      (le_div_iff₀' (slope_pos R)).mp (small.trans (min_le_right _ _)))

private theorem head_le (A : ℝ → Matrices) (t : ℝ) (R : Matrices) :
    ‖derivatives 0 A t-frozenJet 0 R‖ ≤ ‖derivatives 4 A t-frozenJet 4 R‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have eq : i=0 := Fin.ext (by omega)
  subst i
  exact norm_le_pi_norm (derivatives 4 A t-frozenJet 4 R) (0 : Fin 5)

/-- A single explicit positive radius in the physical fourth-jet norm works
for all nine Fourier matrix units, all positions and all times. -/
theorem periodic_perturbation {T : Type*} (I : Set T) (z : Jet)
    (D : T → Fin 2 → PrincipalBridge.Torus → Mat)
    (smooth : ∀ t ∈ I, ContDiff ℝ ∞ (lifted (D t)).uncurry)
    (near : ∀ t ∈ I, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      ‖derivatives 4 (fun u => lifted (D t) u y) x-frozenJet 4 (referenceMatrices z)‖ ≤ jetRadius (referenceMatrices z) ∧
      ‖derivatives 4 (fun u => lifted (D t) x u) y-frozenJet 4 (referenceMatrices z)‖ ≤ jetRadius (referenceMatrices z)) :
    0 < jetRadius (referenceMatrices z) ∧
      (∑ p : Index, tolerance * ‖unitOp p‖)*radius4 ≤ 81/1600 ∧
      ∀ t ∈ I, ∀ p : Index, ∀ d ∈ directions, PeriodicFour (perturb (D t) z p d) tolerance := by
  refine ⟨radius_positive _,threshold,?_⟩
  intro t ht p d hd
  have hb : d ∈ Metric.closedBall (0 : Direction) 1 := by
    change ThreeSymbol.lengthSq d.1 d.2 = 1 at hd
    simpa [Metric.mem_closedBall,dist_zero_right,radius,hd] using EllipticDirectionControl.norm_le_radius d
  have sg : ContDiff ℝ 4 (gramEntry (D t) p d).uncurry := by
    apply smooth_entry ((lifted (D t)).uncurry) (fun _ => d) 4 _ contDiff_const
    intro a b c
    exact (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp
      ((smooth t ht).of_le (WithTop.coe_le_coe.mpr (le_top : (4:ℕ∞) ≤ ⊤)))))
  have sx (y : ℝ) : ContDiff ℝ ∞ (fun u => lifted (D t) u y) :=
    (smooth t ht).comp (contDiff_id.prodMk contDiff_const)
  have sy (x : ℝ) : ContDiff ℝ ∞ (fun u => lifted (D t) x u) :=
    (smooth t ht).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨sg.sub contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro y x; simp [perturb,gramEntry,AddCircle.coe_add_period]
  · intro x y; simp [perturb,gramEntry,AddCircle.coe_add_period]
  · intro x hx y hy
    exact slice_bound z p d hb _ (sx y) x 0 (Or.inl rfl)
      ((head_le _ _ _).trans (near t ht x hx y hy).1)
  · intro y hy x hx
    exact slice_bound z p d hb _ (sx y) x 4 (Or.inr rfl) (near t ht x hx y hy).1
  · intro x hx y hy
    exact slice_bound z p d hb _ (sy x) y 4 (Or.inr rfl) (near t ht x hx y hy).2

#print axioms reference_combined
#print axioms periodic_perturbation

end
end Schlafli.GramPhysicalPerturbation
