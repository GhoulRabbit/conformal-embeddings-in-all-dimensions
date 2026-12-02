import Conformal49.FiniteFamilyBounds
import Conformal49.FiniteModelFamily

/-! Closure of uniform finite-jet estimates for the operations in the
geometric operator and its transport equations, including evaluation on a
fixed compact set inside the regular chart of a smooth model. -/
namespace Conformal49.FiniteFamilyBounds.Estimates
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 700000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] {b : Budget ι} {U : Set X}

theorem linear_function (L : X →L[ℝ] Y) (U : Set X) (M : ℝ) (bound : ∀ x ∈ U, ‖L x‖ ≤ M) :
    Estimates b U (fun _ => (L : X → Y)) := by
  refine ⟨fun _ => L.contDiff.contDiffOn,fun n => ⟨0,fun _ _ => ⟨max ‖L‖ M,
    L.opNorm_nonneg.trans (le_max_left ..),fun _ _ => ?_⟩⟩⟩
  exact FiniteJetProducts.linear L n (le_max_left ..) (fun x hx => (bound x hx).trans (le_max_right ..))

theorem add {f g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g) (uo : IsOpen U) :
    Estimates b U (fun i x => f i x + g i x) :=
  (p.pair q uo).post uo (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

theorem sub {f g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g) (uo : IsOpen U) :
    Estimates b U (fun i x => f i x - g i x) :=
  (p.pair q uo).post uo (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

theorem smul {f : ι → X → ℝ} {g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g) (uo : IsOpen U) :
    Estimates b U (fun i x => f i x • g i x) := p.bilinear q uo (ContinuousLinearMap.lsmul ℝ ℝ (E := Y))

theorem mul {f g : ι → X → ℝ} (p : Estimates b U f) (q : Estimates b U g) (uo : IsOpen U) :
    Estimates b U (fun i x => f i x * g i x) := p.bilinear q uo (ContinuousLinearMap.mul ℝ ℝ)

theorem apply {f : ι → X → Y →L[ℝ] Z} {g : ι → X → Y} (p : Estimates b U f) (q : Estimates b U g)
    (uo : IsOpen U) : Estimates b U (fun i x => f i x (g i x)) :=
  p.bilinear q uo (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z))

theorem sum {κ : Type} (s : Finset κ) (f : κ → ι → X → Y) (uo : IsOpen U)
    (each : ∀ j ∈ s, Estimates b U (f j)) : Estimates b U (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (constant (b := b) (0:Y) U)
  | @insert a s ha ih =>
    have p := each a (Finset.mem_insert_self ..)
    have q := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert ha] using p.add q uo

theorem tuple {κ : Type} [Fintype κ] (f : κ → ι → X → Y) (uo : IsOpen U)
    (each : ∀ j, Estimates b U (f j)) : Estimates b U (fun i x j => f j i x) := by
  classical
  refine ⟨fun i => contDiffOn_pi.mpr (fun j => (each j).smooth i),?_⟩
  intro n
  choose k cost using fun j => (each j).orders n
  let L := Finset.univ.sup k
  refine ⟨L,?_⟩
  intro M mn
  choose A an cap using fun j => cost j M mn
  let D := ∑ j, A j
  have dn : 0 ≤ D := Finset.sum_nonneg fun j _ => an j
  refine ⟨D,dn,?_⟩
  intro i fit
  apply FiniteJetTuples.tuple uo _ (fun j => (each j).smooth i) n dn
  intro j
  have lj : k j ≤ L := Finset.le_sup (f := k) (Finset.mem_univ j)
  have prior := cap j i (b.lower i lj fit)
  have aj : A j ≤ D := Finset.single_le_sum (fun j _ => an j) (Finset.mem_univ j)
  exact fun m hm x hx => (prior m hm x hx).trans aj

theorem compact_model {f : ι → X → Y} (p : Estimates b U f) (uo : IsOpen U) {V : Set Y} (vo : IsOpen V)
    (h : Y → Z) (sh : ContDiffOn ℝ ∞ h V) (S : Set Y) (cs : IsCompact S) (sub : S ⊆ V)
    (inside : ∀ i, MapsTo (f i) U S) : Estimates b U (fun i => h ∘ f i) := by
  refine ⟨fun i => sh.comp (p.smooth i) (fun _ hx => sub (inside i hx)),?_⟩
  intro n
  obtain ⟨A,an,outer⟩ := FiniteModelFamily.compact_jets V vo h sh S cs sub n
  apply transform (p.orders n)
  intro B bn
  let D := max 1 B
  have d1 : 1 ≤ D := le_max_left ..
  refine ⟨(n.factorial:ℝ)*A*D^n,by have := zero_le_one.trans d1; positivity,?_⟩
  intro i inner
  exact FiniteJetCalculus.compose uo vo sh (p.smooth i) (fun _ hx => sub (inside i hx)) n an d1
    (fun x hx k hk => outer _ (inside i hx) k hk) (fun k hk x hx => (inner k hk x hx).trans (le_max_right ..))

theorem smooth_model [ProperSpace Y] {f : ι → X → Y} (p : Estimates b U f) (uo : IsOpen U)
    (h : Y → Z) (sh : ContDiff ℝ ∞ h) : Estimates b U (fun i => h ∘ f i) := by
  refine ⟨fun i => sh.comp_contDiffOn (p.smooth i),fun n => transform (p.orders n) ?_⟩
  intro B bn
  obtain ⟨A,an,cap⟩ := FiniteModelFamily.compact_jets univ isOpen_univ h sh.contDiffOn
    (Metric.closedBall (0:Y) B) (isCompact_closedBall ..) (subset_univ _) n
  let D := max 1 B
  have d1 : 1 ≤ D := le_max_left .. 
  refine ⟨(n.factorial:ℝ)*A*D^n,by have := zero_le_one.trans d1; positivity,?_⟩
  intro i pin
  have image (x : X) (hx : x ∈ U) : f i x ∈ Metric.closedBall (0:Y) B := by
    apply mem_closedBall_zero_iff.mpr
    simpa only [norm_iteratedFDeriv_zero] using pin 0 (Nat.zero_le n) x hx
  exact FiniteJetCalculus.compose uo isOpen_univ sh.contDiffOn (p.smooth i) (fun _ _ => mem_univ _) n an d1
    (fun x hx k hk => cap _ (image x hx) k hk) (fun k hk x hx => (pin k hk x hx).trans (le_max_right ..))

theorem pre_linear {V : Set Y} {f : ι → Y → Z} (p : Estimates b V f) (vo : IsOpen V)
    (L : X →L[ℝ] Y) (maps : MapsTo L U V) : Estimates b U (fun i => (f i) ∘ L) := by
  refine ⟨fun i => (p.smooth i).comp L.contDiff.contDiffOn maps,fun n => transform (p.orders n) ?_⟩
  intro A an
  let D := max 1 ‖L‖
  have d1 : 1 ≤ D := le_max_left ..
  refine ⟨A*D^n,mul_nonneg an (pow_nonneg (zero_le_one.trans d1) _),?_⟩
  intro i outer k hk x hx
  have h := InverseJetBounds.pull_linear vo (p.smooth i) L k (maps hx)
  exact h.trans (mul_le_mul (outer k hk _ (maps hx))
    ((pow_le_pow_left₀ L.opNorm_nonneg (le_max_right ..) _).trans (pow_le_pow_right₀ d1 hk))
    (pow_nonneg L.opNorm_nonneg _) an)

end
end Conformal49.FiniteFamilyBounds.Estimates
