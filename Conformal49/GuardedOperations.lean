import Conformal49.GuardedFamilies
import Conformal49.FiniteModelFamily

/-! The number of uniformly controlled input derivatives for these operations
is independent of the output order. Leibniz terms share a single exponent. -/
namespace Conformal49.GuardedFamilies.Estimates
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000
variable {ι X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] {b : Budget ι} {U : ι → Set X}

theorem linear_function (L : X →L[ℝ] Y) (U : ι → Set X) (M : ℝ) (bound : ∀ i x, x ∈ U i → ‖L x‖ ≤ M) :
    Estimates b U (fun _ => (L : X → Y)) := by
  refine ⟨fun _ => L.contDiff.contDiffOn,0,?_⟩
  intro d n _ P p1 _
  let A := max ‖L‖ M
  have an : 0 ≤ A := L.opNorm_nonneg.trans (le_max_left ..)
  refine ⟨A,an,?_⟩
  intro i _ x hx
  exact (FiniteJetProducts.linear L n (le_max_left ..) (fun y hy => (bound i y hy).trans (le_max_right ..)) n le_rfl x hx).trans
    (le_mul_of_one_le_right an (one_le_pow₀ (p1 i)))

theorem bilinear {f : ι → X → Y} {g : ι → X → Z} (p : Estimates b U f) (q : Estimates b U g)
    (uo : ∀ i, IsOpen (U i)) (L : Y →L[ℝ] Z →L[ℝ] W) :
    Estimates b U (fun i x => L (f i x) (g i x)) := by
  obtain ⟨l,li⟩ := p.finite
  obtain ⟨m,mi⟩ := q.finite
  refine ⟨fun i => L.isBoundedBilinearMap.contDiff.comp_contDiffOn ((p.smooth i).prodMk (q.smooth i)),max l m,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,fax⟩ := li d n S P p1 (b.weaken p1 (by omega) (by omega) test)
  obtain ⟨B,bn,gbx⟩ := mi d n S P p1 (b.weaken p1 (by omega) (by omega) test)
  let K (j : ℕ) := (n.choose j:ℝ)*A*B
  have kn (j : ℕ) : 0 ≤ K j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) an) bn
  refine ⟨‖L‖ * ∑ j ∈ Finset.range (n+1), K j,mul_nonneg L.opNorm_nonneg (Finset.sum_nonneg (fun j _ => kn j)),?_⟩
  intro i hi x hx
  have pn := zero_le_one.trans (p1 i)
  have bd := L.norm_iteratedFDerivWithin_le_of_bilinear (p.smooth i) (q.smooth i) (uo i).uniqueDiffOn hx (n := n)
    (WithTop.coe_le_coe.mpr le_top)
  simp_rw [iteratedFDerivWithin_of_isOpen _ (uo i) hx] at bd
  apply bd.trans
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
  apply Finset.sum_le_sum
  intro j hj
  have jn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have exp : (j-d) + ((n-j)-d) ≤ n-d := by omega
  calc
    _ ≤ (n.choose j:ℝ) * (A*(P i)^(j-d)) * (B*(P i)^((n-j)-d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (fax i hi j jn x hx) (Nat.cast_nonneg _))
        (gbx i hi _ (Nat.sub_le ..) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg an (pow_nonneg pn _)))
    _ = K j * (P i)^((j-d)+((n-j)-d)) := by dsimp [K]; rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p1 i) exp) (kn j)

theorem add {f g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g) (uo : ∀ i, IsOpen (U i)) :
    Estimates b U (fun i x => f i x + g i x) :=
  (p.pair q uo).post uo (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

theorem sub {f g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g) (uo : ∀ i, IsOpen (U i)) :
    Estimates b U (fun i x => f i x - g i x) :=
  (p.pair q uo).post uo (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

theorem smul {f : ι → X → ℝ} {g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g) (uo : ∀ i, IsOpen (U i)) :
    Estimates b U (fun i x => f i x • g i x) := p.bilinear q uo (ContinuousLinearMap.lsmul ℝ ℝ (E := Y))

theorem mul {f g : ι → X → ℝ} (p : Estimates b U f) (q : Estimates b U g) (uo : ∀ i, IsOpen (U i)) :
    Estimates b U (fun i x => f i x * g i x) := p.bilinear q uo (ContinuousLinearMap.mul ℝ ℝ)

theorem apply {f : ι → X → Y →L[ℝ] Z} {g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g)
    (uo : ∀ i, IsOpen (U i)) : Estimates b U (fun i x => f i x (g i x)) :=
  p.bilinear q uo (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z))

theorem sum {κ : Type} (s : Finset κ) (f : κ → ι → X → Y) (uo : ∀ i, IsOpen (U i))
    (each : ∀ j ∈ s, Estimates b U (f j)) : Estimates b U (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (constant (b := b) (0:Y) U)
  | @insert a s ha ih =>
    have p := each a (Finset.mem_insert_self ..)
    have q := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert ha] using p.add q uo

theorem tuple {κ : Type} [Fintype κ] (f : κ → ι → X → Y) (uo : ∀ i, IsOpen (U i))
    (each : ∀ j, Estimates b U (f j)) : Estimates b U (fun i x j => f j i x) := by
  classical
  choose l run using fun j => (each j).finite
  let L := Finset.univ.sup l
  refine ⟨fun i => contDiffOn_pi.mpr (fun j => (each j).smooth i),L,?_⟩
  intro d n S P p1 test
  have lj (j : κ) : l j ≤ L := Finset.le_sup (f := l) (Finset.mem_univ j)
  choose A an caps using fun j => run j d n S P p1 (b.weaken p1 (Nat.add_le_add_left (lj j) _) (Nat.add_le_add_left (lj j) _) test)
  let D := ∑ j, A j
  have dn : 0 ≤ D := Finset.sum_nonneg fun j _ => an j
  refine ⟨D,dn,?_⟩
  intro i hi x hx
  have pn := pow_nonneg (zero_le_one.trans (p1 i)) (n-d)
  apply FiniteJetTuples.tuple (uo i) _ (fun j => (each j).smooth i) n (mul_nonneg dn pn) _ n le_rfl x hx
  intro j k hk y hy
  have aj : A j ≤ D := Finset.single_le_sum (fun j _ => an j) (Finset.mem_univ j)
  exact ((GuardedJets.plain (caps j i hi) (p1 i) (an j) le_rfl) k hk y hy).trans (mul_le_mul_of_nonneg_right aj pn)

theorem compact_model {f : ι → X → Y} (p : Estimates b U f) (uo : ∀ i, IsOpen (U i)) {V : Set Y} (vo : IsOpen V)
    (h : Y → Z) (sh : ContDiffOn ℝ ∞ h V) (K : Set Y) (cs : IsCompact K) (sub : K ⊆ V)
    (inside : ∀ i, MapsTo (f i) (U i) K) : Estimates b U (fun i => h ∘ f i) := by
  obtain ⟨l,run⟩ := p.finite
  refine ⟨fun i => sh.comp (p.smooth i) (fun _ hx => sub (inside i hx)),l,?_⟩
  intro d n S P p1 test
  obtain ⟨B,bn,cap⟩ := run d n S P p1 test
  obtain ⟨A,an,outer⟩ := FiniteModelFamily.compact_jets V vo h sh K cs sub n
  refine ⟨GuardedComposition.constant (fun _ => A) (fun _ => B) n,GuardedComposition.constant_nonneg (fun _ => an) (fun _ => bn) n,?_⟩
  intro i hi x hx
  exact GuardedComposition.at_fixed_outer (sh.contDiffAt (vo.mem_nhds (sub (inside i hx))))
    ((p.smooth i).contDiffAt ((uo i).mem_nhds hx)) n d (p1 i) (fun _ => an) (fun _ => bn)
    (fun k hk => outer _ (inside i hx) k hk) (fun k hk => cap i hi k hk x hx)

theorem smooth_model [ProperSpace Y] {f : ι → X → Y} (p : Estimates b U f) (uo : ∀ i, IsOpen (U i))
    (h : Y → Z) (sh : ContDiff ℝ ∞ h) : Estimates b U (fun i => h ∘ f i) := by
  obtain ⟨l,run⟩ := p.finite
  refine ⟨fun i => sh.comp_contDiffOn (p.smooth i),l,?_⟩
  intro d n S P p1 test
  obtain ⟨B,bn,cap⟩ := run d n S P p1 test
  let K := Metric.closedBall (0:Y) B
  have inside (i) (hi : i ∈ S) (x) (hx : x ∈ U i) : f i x ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    simpa only [norm_iteratedFDeriv_zero,Nat.zero_sub,pow_zero,mul_one] using cap i hi 0 (Nat.zero_le n) x hx
  obtain ⟨A,an,outer⟩ := FiniteModelFamily.compact_jets univ isOpen_univ h sh.contDiffOn K (isCompact_closedBall ..) (subset_univ _) n
  refine ⟨GuardedComposition.constant (fun _ => A) (fun _ => B) n,GuardedComposition.constant_nonneg (fun _ => an) (fun _ => bn) n,?_⟩
  intro i hi x hx
  exact GuardedComposition.at_fixed_outer sh.contDiffAt ((p.smooth i).contDiffAt ((uo i).mem_nhds hx)) n d (p1 i)
    (fun _ => an) (fun _ => bn) (fun k hk => outer _ (inside i hi x hx) k hk) (fun k hk => cap i hi k hk x hx)

theorem pre_linear {V : ι → Set Y} {f : ι → Y → Z} (p : Estimates b V f) (vo : ∀ i, IsOpen (V i))
    (L : X →L[ℝ] Y) (maps : ∀ i, MapsTo L (U i) (V i)) : Estimates b U (fun i => (f i) ∘ L) := by
  obtain ⟨l,run⟩ := p.growth
  refine ⟨fun i => (p.smooth i).comp L.contDiff.contDiffOn (maps i),l,?_⟩
  intro d n S P p1 test
  obtain ⟨A,an,cap⟩ := run d n S P p1 test
  refine ⟨A*‖L‖^n,mul_nonneg an (pow_nonneg L.opNorm_nonneg _),?_⟩
  intro i hi x hx
  exact (InverseJetBounds.pull_linear (vo i) (p.smooth i) L n (maps i hx)).trans
    ((mul_le_mul_of_nonneg_right (cap i hi _ (maps i hx)) (pow_nonneg L.opNorm_nonneg _)).trans_eq (mul_right_comm ..))

theorem neg {f : ι → X → Y} (p : Estimates b U f) (uo : ∀ i, IsOpen (U i)) : Estimates b U (fun i x => -f i x) :=
  p.post uo (-(ContinuousLinearMap.id ℝ Y))

end
end Conformal49.GuardedFamilies.Estimates
