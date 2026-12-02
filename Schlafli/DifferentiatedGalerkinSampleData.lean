import Schlafli.DifferentiatedGalerkinPhysicalWeights

namespace Schlafli.DifferentiatedGalerkinSampleData
open Set ParameterVariation PhysicalGalerkin ThreeMovingPencil MovingMetricIdentity MovingEvolution
open NewtonStageCoefficientGrowth NewtonSourceProducts DifferentiatedGalerkinPhysicalWeights
open DifferentiatedGalerkinChartChosen DifferentiatedGalerkinMixedWords DifferentiatedGalerkinSeparated
open PeriodicGeometricExtension
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option allowUnsafeReducibility true
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time ThreeMovingPencil.safeInv Matrix.det MovingMetricIdentity.actualJet

private def fromIdx : ((Fin 2 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) → Entry
  | .inl (d,i,j) => .first d i j
  | .inr (i,j) => .lower i j

private theorem entryFinite : Finite Entry := Finite.of_surjective fromIdx (fun z => by
  cases z with
  | first d i j => exact ⟨.inl (d,i,j),rfl⟩
  | lower i j => exact ⟨.inr (i,j),rfl⟩)
local instance : Fintype Entry := @Fintype.ofFinite _ entryFinite

private theorem package {I α : Type*} [Fintype α] {T₀ h : I→ℝ} {F : α → I→T→ℝ} {Ω : Set T} {J : ℕ}
    (ht : ∀ n,1≤T₀ n) (hn : ∀ n,0≤h n) (bd : ∀ d,Bounds T₀ h Ω J (F d)) :
    ∃ C : ℕ→ℝ, (∀ j,0≤C j) ∧ ∀ d j,j≤J → ∀ n x,x∈Ω →
      ‖iteratedFDeriv ℝ j (F d n) x‖≤C j*(T₀ n)^j*h n := by
  have possible (d : α) (j : ℕ) : ∃ c : ℝ, 0≤c ∧ (j≤J → ∀ n x,x∈Ω →
      ‖iteratedFDeriv ℝ j (F d n) x‖≤c*(T₀ n)^j*h n) := by
    by_cases z : j≤J
    · obtain ⟨C,cn,b⟩ := (bd d).estimate j z
      exact ⟨C,cn,fun _ => b⟩
    · exact ⟨0,le_rfl,fun p => (z p).elim⟩
  choose A an a using possible
  exact ⟨fun j => ∑ d,A d j,fun _ => Finset.sum_nonneg fun d _ => an d _,fun d j jJ n x hx =>
    (a d j jJ n x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f:=fun d => A d j) (fun d _ => an d j) (Finset.mem_univ d))
      (pow_nonneg (zero_le_one.trans (ht n)) _)) (hn n))⟩

/-- True physical PDE data from a guarded family of Fourier stages and actual raw
error. Only the error carries the amplitude; matrix and inverse are read on the
existing compact positive-determinant tube. One may choose either the exact
previous scale of each sample or the larger current scale. -/
theorem inputs :
    ∃ η : ℝ, 0<η ∧ ∀ {I : Type*} (σ : I→Sample η) (T₀ h : I→ℝ), (∀ n, (σ n).scale≤T₀ n) → (∀ n,0≤h n) →
    ∀ (s : I→ℝ) (u : I→T→T) (v : I→T→N) (w : I→T→ℝ) (e : I→T→J3),
    (∀ n,(σ n).Z=fun x => (actualJet (s n) (u n) (v n) x,w n x)) →
    ∀ {R : ℝ}, R≤1 → (∀ n,ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R)) →
    (∀ n,ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R)) → (∀ n,ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R)) →
    ∀ k : ℕ, (∀ i j,Bounds T₀ h (Metric.ball (0:T) 1) (k+3) (fun n x => e n x i j)) →
    ∃ K : ℝ,∃ X Y C D : ℕ→ℝ, 0≤K ∧ (∀ j,0≤X j) ∧ (∀ j,0≤Y j) ∧ (∀ j,0≤C j) ∧ (∀ j,0≤D j) ∧
      Data T₀ h s u v w e k 0 R K X Y C D := by
  obtain ⟨η,ep,K,compact,incl,sm,into,grow⟩ := uniform_raw
  refine ⟨η,ep,?_⟩
  intro I σ T₀ h scale hn s u v w e eq R hr su sv sw k raw
  let O := Metric.ball (0:T) 1
  have ht n := ((σ n).ht (σ n).n).trans (scale n)
  have sub : O⊆NewtonStageCoefficientGrowth.input := Metric.ball_subset_closedBall
  have ro : Metric.ball (0:T) R ⊆ O := Metric.ball_subset_ball hr
  have inner : Metric.closedBall (0:T) (1/3)⊆O := Metric.closedBall_subset_ball (by norm_num)
  have positive n x (hx : x∈O) : (σ n).Z x ∈ admiss := incl (into _ x (sub hx))
  have fstJet (n : I) (x : T) : (actualJet (s n) (u n) (v n) x).1=s n := by unfold actualJet; rfl
  have small (g : Bdl→ℝ) (hg : ContDiffOn ℝ ∞ g admiss) : ∃ V : ℝ, 0≤V ∧
      ∀ (n : I) j,j≤5 → ∀ x∈O, ‖iteratedFDeriv ℝ j (g ∘ (σ n).Z) x‖≤V := by
    obtain ⟨V,vn,bd⟩ := DifferentiatedGalerkinNewtonGuard.fixed ep.le K compact incl sm into g hg
    exact ⟨V,vn,fun n j m x hx => bd (σ n) j m x (sub hx)⟩
  have stages (j : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ n x,x∈O → ‖iteratedFDeriv ℝ j (σ n).Z x‖≤C*(T₀ n)^j := by
    obtain ⟨C,cn,b⟩ := grow j
    exact ⟨C,cn,fun n x hx => (b (σ n) x (sub hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ((σ n).ht (σ n).n)) (scale n) _) cn)⟩
  have weighted (g : Bdl→ℝ) (hg : ContDiffOn ℝ ∞ g admiss) :
      Bounds T₀ (fun _ => 1) O (k+3) (fun n => g ∘ (σ n).Z) := by
    refine ⟨fun n => hg.comp (sm _).contDiffOn (fun x hx => positive n x hx),fun j _ => ?_⟩
    obtain ⟨C,cn,b⟩ := NewtonGuardedComposition.composition T₀ (fun n => zero_le_one.trans (ht n)) (fun n => (σ n).Z)
      O K admiss compact domain_open incl g hg (fun n => sm _) (fun n x hx => into _ x (sub hx)) stages j
    exact ⟨C,cn,fun n x hx => by simpa only [mul_one] using b n x hx⟩
  choose L ln low using fun z => small (mat z) (mat_smooth z)
  obtain ⟨X,xn,xb⟩ := package ht (fun _ => zero_le_one) (fun z => weighted (mat z) (mat_smooth z))
  obtain ⟨C,cn,cb⟩ := package ht (fun _ => zero_le_one)
    (fun z : Six×Six => weighted (inverse z.1 z.2) (inverse_smooth _ _))
  obtain ⟨Y,yn,yb⟩ := package ht hn (GeometricJetForcing.real_forcing O Metric.isOpen_ball T₀ h (fun n => zero_le_one.trans (ht n)) hn
    (fun n => (σ n).Z) e K admiss compact domain_open incl (fun x hx => (true_guard x hx).1) (fun x hx => (true_guard x hx).2)
    (fun _ hx => hx.2) (fun n => sm _) (fun n x hx => into _ x (sub hx)) stages (k+3) raw)
  obtain ⟨D,dn,db⟩ := package ht hn (fun i : Fin 3 => (weighted divide divide_smooth).mul Metric.isOpen_ball
    (fun n => zero_le_one.trans (ht n)) hn (raw i i))
  refine ⟨∑ z,L z,X,Y,C,D,Finset.sum_nonneg fun z _ => ln z,xn,yn,cn,dn,?_⟩
  constructor
  · intro n z j jm x hx
    have b := low z n j (by omega) x (inner hx)
    rw [eq, mat_eq] at b
    exact b.trans (Finset.single_le_sum (fun z _ => ln z) (Finset.mem_univ z))
  · intro n z j jm x hx
    have b := xb z j jm n x (inner hx)
    rw [eq,mat_eq,mul_one] at b; exact b
  · intro n i j jm x hx
    have b := yb i j jm n x (inner hx)
    dsimp only at b
    simp only [eq,GeometricJetForcing.alpha,fstJet] at b
    exact b
  · exact su
  · exact sv
  · exact sw
  · exact fun n i => ((raw i i).smooth n).mono ro
  · intro n x hx
    have p := (positive n x (ro hx)).2
    change 0<1+((σ n).Z x).1.1*((σ n).Z x).2 at p
    simpa only [eq,fstJet] using p
  · intro n x hx
    have p := (true_guard _ (positive n x (ro hx))).1
    simp only [eq] at p
    exact p
  · intro j jm n q r x hx
    have b := cb (q,r) j (by omega) n x (ro hx)
    rw [eq,inverse_eq,mul_one] at b
    simpa only [Nat.add_zero] using b
  · intro j jm n i x hx
    have b := db i j (by omega) n x (ro hx)
    rw [eq] at b
    change ‖iteratedFDeriv ℝ j (fun x => divide (actualJet (s n) (u n) (v n) x,w n x)*e n x i i) x‖≤_ at b
    rw [divide_eq] at b
    exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ht n) (Nat.le_succ j)) (dn j)) (hn n))

#print axioms inputs
end
end Schlafli.DifferentiatedGalerkinSampleData
