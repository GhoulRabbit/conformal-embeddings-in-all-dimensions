import Conformal49.FamilyOperations

/-! Bounds on coordinate images which vary with the background.
Both the input order and all numerical constants are still chosen
before the background; the open sets need not have a common boundary. -/
namespace Conformal49.MovingFamilyJets
open Set Filter FiniteFamilyBounds PhysicalJetBounds
open scoped ContDiff Topology
noncomputable section
variable {ι X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] {b : Budget ι}

structure On (b : Budget ι) (U : ι → Set X) (f : ι → X → Y) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (U i)
  orders : ∀ n, Uniform b (fun i A => JetsOn (U i) (f i) n A)

namespace On
variable {U : ι → Set X} {V : ι → Set Y} {f : ι → X → Y} {g : ι → X → Z}

theorem of_fixed {D : Set X} (p : Estimates b D f) : On b (fun _ => D) f := ⟨p.smooth,p.orders⟩
theorem fixed {D : Set X} (p : On b (fun _ => D) f) : Estimates b D f := ⟨p.smooth,p.orders⟩

theorem restrict (p : On b U f) {D : ι → Set X} (sub : ∀ i, D i ⊆ U i) : On b D f :=
  ⟨fun i => (p.smooth i).mono (sub i),fun n => transform (p.orders n)
    (fun M mn => ⟨M,mn,fun i h k hk x hx => h k hk x (sub i hx)⟩)⟩

theorem constant (v : Y) (U : ι → Set X) : On b U (fun _ _ => v) :=
  (of_fixed (Estimates.constant (b := b) v (univ : Set X))).restrict (fun _ => subset_univ _)

theorem post (p : On b U f) (uo : ∀ i, IsOpen (U i)) (L : Y →L[ℝ] Z) : On b U (fun i => L ∘ f i) := by
  refine ⟨fun i => L.contDiff.comp_contDiffOn (p.smooth i),fun n => transform (p.orders n) ?_⟩
  exact fun A an => ⟨‖L‖*A,mul_nonneg L.opNorm_nonneg an,fun i => FiniteJetCalculus.linear_left (uo i) (p.smooth i) L n⟩

theorem deriv (p : On b U f) (uo : ∀ i, IsOpen (U i)) : On b U (fun i => fderiv ℝ (f i)) :=
  ⟨fun i => (p.smooth i).fderiv_of_isOpen (uo i) (m := (∞ : WithTop ℕ∞)) (by simp),
    fun n => transform (p.orders (n+1)) (fun A an => ⟨A,an,fun _ => FiniteJetTuples.derivative n⟩)⟩

theorem pair (p : On b U f) (q : On b U g) (uo : ∀ i, IsOpen (U i)) : On b U (fun i x => (f i x,g i x)) := by
  refine ⟨fun i => (p.smooth i).prodMk (q.smooth i),fun n => combine (p.orders n) (q.orders n) ?_⟩
  exact fun A B an _ => ⟨max A B,an.trans (le_max_left ..),fun i => FiniteJetTuples.pair (uo i) (p.smooth i) (q.smooth i) n an⟩

theorem bilinear (p : On b U f) (q : On b U g) (uo : ∀ i, IsOpen (U i)) (L : Y →L[ℝ] Z →L[ℝ] W) :
    On b U (fun i x => L (f i x) (g i x)) := by
  refine ⟨fun i => (L.contDiff.comp_contDiffOn (p.smooth i)).clm_apply (q.smooth i),
    fun n => combine (p.orders n) (q.orders n) ?_⟩
  exact fun A B an bn => ⟨_,by positivity,fun i => FiniteJetProducts.bilinear (uo i) L (p.smooth i) (q.smooth i) n an bn⟩

theorem compose {h : ι → Y → Z} (p : On b V h) (q : On b U f) (uo : ∀ i, IsOpen (U i)) (vo : ∀ i, IsOpen (V i))
    (maps : ∀ i, MapsTo (f i) (U i) (V i)) : On b U (fun i => (h i) ∘ (f i)) := by
  refine ⟨fun i => (p.smooth i).comp (q.smooth i) (maps i),fun n => combine (p.orders n) (q.orders n) ?_⟩
  intro A B an bn
  let D := max 1 B
  have d1 : 1 ≤ D := le_max_left ..
  refine ⟨(n.factorial:ℝ)*A*D^n,by have := zero_le_one.trans d1; positivity,?_⟩
  exact fun i ho hi => FiniteJetCalculus.compose (uo i) (vo i) (p.smooth i) (q.smooth i) (maps i) n an d1
    (fun x hx k hk => ho k hk _ (maps i hx)) (fun k hk x hx => (hi k hk x hx).trans (le_max_right ..))

theorem add {g : ι → X → Y} (p : On b U f) (q : On b U g) (uo : ∀ i, IsOpen (U i)) :
    On b U (fun i x => f i x + g i x) :=
  (p.pair q uo).post uo (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

theorem neg (p : On b U f) (uo : ∀ i, IsOpen (U i)) : On b U (fun i x => -(f i x)) :=
  p.post uo (-ContinuousLinearMap.id ℝ Y)

theorem mul {f g : ι → X → ℝ} (p : On b U f) (q : On b U g) (uo : ∀ i, IsOpen (U i)) :
    On b U (fun i x => f i x * g i x) := p.bilinear q uo (ContinuousLinearMap.mul ℝ ℝ)

theorem apply {a : ι → X → Y →L[ℝ] Z} (p : On b U a) (q : On b U f) (uo : ∀ i, IsOpen (U i)) :
    On b U (fun i x => a i x (f i x)) := p.bilinear q uo (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z))

theorem sum {κ : Type} (s : Finset κ) (f : κ → ι → X → Y) (uo : ∀ i, IsOpen (U i))
    (each : ∀ j ∈ s, On b U (f j)) : On b U (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (constant (b := b) (0:Y) U)
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (each a (Finset.mem_insert_self ..)).add
      (ih (fun j hj => each j (Finset.mem_insert_of_mem hj))) uo

theorem tuple {κ : Type} [Fintype κ] (f : κ → ι → X → Y) (uo : ∀ i, IsOpen (U i))
    (each : ∀ j, On b U (f j)) : On b U (fun i x j => f j i x) := by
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
  apply FiniteJetTuples.tuple (uo i) _ (fun j => (each j).smooth i) n dn
  intro j
  have prior := cap j i (b.lower i (show k j ≤ L from Finset.le_sup (f := k) (Finset.mem_univ j)) fit)
  have aj : A j ≤ D := Finset.single_le_sum (fun j _ => an j) (Finset.mem_univ j)
  exact fun m hm x hx => (prior m hm x hx).trans aj

end On
end
end Conformal49.MovingFamilyJets
