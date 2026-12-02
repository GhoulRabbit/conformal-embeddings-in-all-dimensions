import Conformal49.FiniteJetProducts
import Conformal49.FiniteJetTuples

/-! Finite regularity estimates with explicit quantifier order. An input
derivative order is chosen first. A numerical output bound may depend on
the numerical input bound, but never on which background satisfies it. -/
namespace Conformal49.FiniteFamilyBounds
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 650000

structure Budget (ι : Type) where
  test : ι → ℕ → ℝ → Prop
  lower : ∀ i {k n M}, k ≤ n → test i n M → test i k M

variable {ι X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

def input (U : Set X) (G : ι → X → Y) : Budget ι :=
  ⟨fun i n M => JetsOn U (G i) n M,by intro i k n M h b; exact lower_order b h⟩

variable (b : Budget ι)

def Uniform (P : ι → ℝ → Prop) : Prop :=
  ∃ k : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, b.test i k M → P i A

structure Estimates (U : Set X) (f : ι → X → Y) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U
  orders : ∀ n, Uniform b (fun i A => JetsOn U (f i) n A)

variable {b}

theorem combine {P Q R : ι → ℝ → Prop} (p : Uniform b P) (q : Uniform b Q)
    (law : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i A → Q i B → R i C) : Uniform b R := by
  obtain ⟨k,ak⟩ := p
  obtain ⟨l,al⟩ := q
  refine ⟨max k l,?_⟩
  intro M mn
  obtain ⟨A,an,pa⟩ := ak M mn
  obtain ⟨B,bn,pb⟩ := al M mn
  obtain ⟨C,cn,r⟩ := law A B an bn
  exact ⟨C,cn,fun i t => r i (pa i (b.lower i (le_max_left ..) t)) (pb i (b.lower i (le_max_right ..) t))⟩

theorem transform {P Q : ι → ℝ → Prop} (p : Uniform b P)
    (law : ∀ A, 0 ≤ A → ∃ C, 0 ≤ C ∧ ∀ i, P i A → Q i C) : Uniform b Q := by
  obtain ⟨k,ak⟩ := p
  refine ⟨k,?_⟩
  intro M mn
  obtain ⟨A,an,src⟩ := ak M mn
  obtain ⟨C,cn,dest⟩ := law A an
  exact ⟨C,cn,fun i ti => dest i (src i ti)⟩

namespace Estimates
variable {U : Set X} {f : ι → X → Y} {g : ι → X → Z}

theorem congr_on (p : Estimates b U f) (uo : IsOpen U) {h : ι → X → Y}
    (eqn : ∀ i, EqOn (h i) (f i) U) : Estimates b U h := by
  refine ⟨fun i => (p.smooth i).congr (eqn i),fun n => transform (p.orders n) ?_⟩
  intro A an
  refine ⟨A,an,?_⟩
  intro i prior k hk x hx
  have d := (eqn i).iteratedFDerivWithin (𝕜 := ℝ) k hx
  simp only [iteratedFDerivWithin_of_isOpen _ uo hx] at d
  rw [d]; exact prior k hk x hx

theorem post (p : Estimates b U f) (uo : IsOpen U) (L : Y →L[ℝ] Z) :
    Estimates b U (fun i => L ∘ f i) := by
  refine ⟨fun i => L.contDiff.comp_contDiffOn (p.smooth i),fun n => transform (p.orders n) ?_⟩
  exact fun A an => ⟨‖L‖*A,mul_nonneg L.opNorm_nonneg an,fun i => FiniteJetCalculus.linear_left uo (p.smooth i) L n⟩

theorem derivative (p : Estimates b U f) (uo : IsOpen U) : Estimates b U (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i => (p.smooth i).fderiv_of_isOpen uo (m := (∞ : WithTop ℕ∞)) (by simp),
    fun n => transform (p.orders (n+1)) ?_⟩
  exact fun A an => ⟨A,an,fun _ => FiniteJetTuples.derivative n⟩

theorem pair (p : Estimates b U f) (q : Estimates b U g) (uo : IsOpen U) :
    Estimates b U (fun i x => (f i x,g i x)) := by
  refine ⟨fun i => (p.smooth i).prodMk (q.smooth i),fun n => combine (p.orders n) (q.orders n) ?_⟩
  exact fun A B an _ => ⟨max A B,an.trans (le_max_left ..),fun i => FiniteJetTuples.pair uo (p.smooth i) (q.smooth i) n an⟩

theorem bilinear (p : Estimates b U f) (q : Estimates b U g) (uo : IsOpen U) (L : Y →L[ℝ] Z →L[ℝ] W) :
    Estimates b U (fun i x => L (f i x) (g i x)) := by
  refine ⟨fun i => (L.contDiff.comp_contDiffOn (p.smooth i)).clm_apply (q.smooth i),
    fun n => combine (p.orders n) (q.orders n) ?_⟩
  exact fun A B an bn => ⟨_,by positivity,fun i => FiniteJetProducts.bilinear uo L (p.smooth i) (q.smooth i) n an bn⟩

theorem compose {V : Set Y} {h : ι → Y → Z} (p : Estimates b V h) (q : Estimates b U f)
    (uo : IsOpen U) (vo : IsOpen V) (maps : ∀ i, MapsTo (f i) U V) :
    Estimates b U (fun i => (h i) ∘ (f i)) := by
  refine ⟨fun i => (p.smooth i).comp (q.smooth i) (maps i),fun n => combine (p.orders n) (q.orders n) ?_⟩
  intro A B an bn
  let D := max 1 B
  have d1 : 1 ≤ D := le_max_left ..
  refine ⟨(n.factorial:ℝ)*A*D^n,by have := zero_le_one.trans d1; positivity,?_⟩
  intro i outer inner
  exact FiniteJetCalculus.compose uo vo (p.smooth i) (q.smooth i) (maps i) n an d1
    (fun x hx k hk => outer k hk _ (maps i hx)) (fun k hk x hx => (inner k hk x hx).trans (le_max_right ..))

theorem constant (v : Y) (U : Set X) : Estimates b U (fun (_ : ι) _ => v) := by
  refine ⟨fun _ => contDiffOn_const,?_⟩
  intro n
  refine ⟨0,fun _ _ => ⟨‖v‖,norm_nonneg _,?_⟩⟩
  intro _ _ k _ x _
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ k => rw [iteratedFDeriv_succ_const]; simp

theorem mono (p : Estimates b U f) {S : Set X} (sub : S ⊆ U) : Estimates b S f := by
  refine ⟨fun i => (p.smooth i).mono sub,fun n => transform (p.orders n) ?_⟩
  exact fun A an => ⟨A,an,fun _ prior k hk x hx => prior k hk x (sub hx)⟩

end Estimates
end
end Conformal49.FiniteFamilyBounds
