import Schlafli.ConcreteNewtonStageTails
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonPhysicalBounds NewtonTorusSmoothing
noncomputable section

variable {I : Type*} {T : I → ℝ} {D : Set P}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same exponent increases by just one per derivative. Constants depend
on the derivative order, while the preceding cutoff may go to infinity. -/
structure JetGrowth (T : I → ℝ) (D : Set P) (a : ℕ) (f : I → P → V) : Prop where
  smooth : ∀ i j : _, ContDiff ℝ (j:ℕ) (f i)
  atOrder : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ D →
    ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C*(T i)^(j+a)

namespace JetGrowth

variable {a b : ℕ} {f g : I → P → V}

theorem weaken (h : JetGrowth T D a f) (ht : ∀ i, 1 ≤ T i) (hle : a ≤ b) :
    JetGrowth T D b f := by
  refine ⟨h.smooth,fun j => ?_⟩
  obtain ⟨C,hC,t⟩ := h.atOrder j
  exact ⟨C,hC,fun i x hx => (t i x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (ht i) (Nat.add_le_add_left hle j)) hC)⟩

theorem fixed (ht : ∀ i, 1 ≤ T i) (K : Set P) (hk : IsCompact K) (hD : D ⊆ K)
    (f : P → V) (hf : ∀ j : ℕ, ContDiff ℝ j f) : JetGrowth T D 0 (fun _ => f) := by
  refine ⟨fun _ j => hf j,fun j => ?_⟩
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn ((hf j).continuous_iteratedFDeriv le_rfl).continuousOn
  refine ⟨max 0 A, le_max_left _ _,fun i x hx => ?_⟩
  exact ((hA x (hD hx)).trans (le_max_right 0 A)).trans
    (le_mul_of_one_le_right (le_max_left _ _) (one_le_pow₀ (ht i)))

theorem add (h : JetGrowth T D a f) (k : JetGrowth T D a g) :
    JetGrowth T D a (fun i x => f i x+g i x) := by
  refine ⟨fun i j => (h.smooth i j).add (k.smooth i j), fun j => ?_⟩
  obtain ⟨C,hC,u⟩ := h.atOrder j
  obtain ⟨A,hA,v⟩ := k.atOrder j
  refine ⟨C+A,add_nonneg hC hA, fun i x hx => ?_⟩
  rw [iteratedFDeriv_add_apply' (h.smooth i j).contDiffAt (k.smooth i j).contDiffAt,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (u i x hx) (v i x hx))

theorem applyLinear (h : JetGrowth T D a f) (L : V →L[ℝ] W) :
    JetGrowth T D a (fun i x => L (f i x)) := by
  refine ⟨fun i j => L.contDiff.comp (h.smooth i j),fun j => ?_⟩
  obtain ⟨C,hC,t⟩ := h.atOrder j
  refine ⟨‖L‖*C,mul_nonneg (norm_nonneg _) hC,fun i x hx => ?_⟩
  change ‖iteratedFDeriv ℝ j (L ∘ f i) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (h.smooth i j).contDiffAt le_rfl, mul_assoc]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (t i x hx) (norm_nonneg _))

theorem deriv (h : JetGrowth T D a f) : JetGrowth T D (a+1) (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i j => (h.smooth i (j+1)).fderiv_right (by norm_cast),fun j => ?_⟩
  obtain ⟨C,hC,t⟩ := h.atOrder (j+1)
  refine ⟨C,hC,fun i x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv,show j+(a+1) = j+1+a by omega]
  exact t i x hx

theorem mul {f g : I → P → ℝ} (h : JetGrowth T D a f) (k : JetGrowth T D b g)
    (ht : ∀ i, 1 ≤ T i) : JetGrowth T D (a+b) (fun i x => f i x*g i x) := by
  choose C hc u using h.atOrder
  choose A ha v using k.atOrder
  refine ⟨fun i j => (h.smooth i j).mul (k.smooth i j), fun j => ?_⟩
  let w : ℕ → ℝ := fun p => (j.choose p : ℝ)*C p*A (j-p)
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc p)) (ha _)
  refine ⟨∑ p ∈ Finset.range (j+1), w p,Finset.sum_nonneg (fun p _ => hw p), fun i x hx => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (h.smooth i j) (k.smooth i j) x le_rfl).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have hle : p ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  have zero : 0 ≤ T i := zero_le_one.trans (ht i)
  have row := mul_le_mul (mul_le_mul_of_nonneg_left (u p i x hx) (Nat.cast_nonneg (j.choose p)))
    (v (j-p) i x hx) (norm_nonneg _) (by have := hc p; positivity)
  refine row.trans_eq ?_
  dsimp [w]
  rw [show j+(a+b)= (p+a)+(j-p+b) by omega,pow_add]
  ring

/-- From a guarded low norm of the true preceding partial sum, Bernstein's
explicit physical estimate gives each derivative; the raw steps need no
separately assumed uniform high norms. -/
theorem ambientGrowth {θ : ℕ → ℝ} (mono : Monotone θ) (ht : ∀ n, 1 ≤ θ n)
    (v : ℕ → Field) (M : ℝ) (hm : 0 ≤ M)
    (guard : ∀ n, normAt 0 (ambient θ v (n+1)) ≤ M) :
    JetGrowth θ D 3 (fun n x => (ambient θ v (n+1) (descend x)).re) := by
  have repr (n : ℕ) := ambient_reproject mono v n
  refine ⟨fun n j => by rw [repr]; exact Complex.reCLM.contDiff.comp (lift_smooth _ _),fun j => ?_⟩
  refine ⟨125*‖omega‖^j*M,by positivity,fun n x _ => ?_⟩
  rw [repr]
  have bb := real_bernstein j _ (ht n) (ambient θ v (n+1)) x
  rw [banded_fixed (ambient_banded mono v n)] at bb
  refine bb.trans ((mul_le_mul_of_nonneg_left (guard n) (by have := ht n; positivity)).trans_eq ?_)
  ring

end JetGrowth
#print axioms JetGrowth.mul
#print axioms JetGrowth.ambientGrowth
end
end Schlafli.ConcreteNewtonStage


