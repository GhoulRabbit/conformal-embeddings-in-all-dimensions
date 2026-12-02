import Schlafli.MovingMixedCoefficient
import Schlafli.NewtonBackgroundGuard
import Schlafli.ConcreteNewtonStage
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.FourierRawJetBounds
open MovingMetricIdentity ThreeMovingPencil NewtonPhysicalBounds NewtonTorusSmoothing
open MovingCoefficientJetGuard
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1000000

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All full derivatives up to n on the specified domain have norm at most C. -/
structure Bound (n : ℕ) (C : ℝ) (f : X → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  size : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C

theorem finite_le (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)

theorem Bound.weaken {n m C} {f : X → E} (h : Bound n C f) (hm : m ≤ n) : Bound m C f :=
  ⟨h.smooth,fun _ hk => h.size _ (hk.trans hm)⟩

theorem constant (n : ℕ) {C : ℝ} (v : E) (hv : ‖v‖ ≤ C) : Bound (X:=X) n C (fun _ => v) := by
  refine ⟨contDiff_const,?_⟩
  intro k _ x
  cases k with
  | zero => simpa using hv
  | succ k => simpa [iteratedFDeriv_succ_const] using (norm_nonneg v).trans hv

private theorem projected {n} {C : ℝ} {f : X → E} (L : E →L[ℝ] F) (hf : ContDiff ℝ ∞ f)
    (h : Bound n C (fun y => L (f y))) {k} (hk : k ≤ n) (x : X) (v : Fin k → X) :
    ‖L (iteratedFDeriv ℝ k f x v)‖ ≤ C*∏ j, ‖v j‖ := by
  have e := L.iteratedFDeriv_comp_left hf.contDiffAt (finite_le k) (x:=x)
  have z := (iteratedFDeriv ℝ k (fun y => L (f y)) x).le_opNorm v
  rw [show (fun y => L (f y)) = L ∘ f from rfl, e] at z
  have hb := h.size k hk x
  change ‖iteratedFDeriv ℝ k (L ∘ f) x‖ ≤ C at hb
  rw [e] at hb
  exact z.trans (mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem assemble_pi {ι : Type*} [Fintype ι] {n C} (hC : 0 ≤ C) {f : X → ι → E}
    (h : ∀ i, Bound n C (fun x => f x i)) : Bound n C f := by
  have hf := contDiff_pi.mpr (fun i => (h i).smooth)
  refine ⟨hf,fun k hk x => ContinuousMultilinearMap.opNorm_le_bound hC ?_⟩
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  exact fun i => projected (ContinuousLinearMap.proj (R:=ℝ) i) hf (h i) hk x v

theorem assemble_prod {n C} (hC : 0 ≤ C) {f : X → E × F}
    (h : Bound n C (fun x => (f x).1)) (g : Bound n C (fun x => (f x).2)) : Bound n C f := by
  have hf : ContDiff ℝ ∞ f := h.smooth.prodMk g.smooth
  refine ⟨hf,fun k hk x => ContinuousMultilinearMap.opNorm_le_bound hC ?_⟩
  intro v
  rw [Prod.norm_def]
  exact max_le (projected (ContinuousLinearMap.fst ℝ E F) hf h hk x v)
    (projected (ContinuousLinearMap.snd ℝ E F) hf g hk x v)

/-- One physical directional derivative spends one derivative and the
operator norm of its direction. -/
theorem direction {n C} {f : X → E} (h : Bound (n+1) C f) (v : X) (hv : ‖v‖ ≤ 1) :
    Bound n C (fun x => fderiv ℝ f x v) := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  refine ⟨hs.clm_apply contDiff_const,?_⟩
  intro k hk x
  have z := norm_iteratedFDeriv_clm_apply_const (c:=v) (x:=x) hs.contDiffAt (finite_le k)
  rw [norm_iteratedFDeriv_fderiv] at z
  exact z.trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans (h.size _ (by omega) _))

private theorem basis_bound (i : I) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  simp [basis,Matrix.one_apply]; split <;> norm_num

private theorem scalar_deriv {m : ℕ} {C : ℝ} {f : P → ℝ} (h : Bound (m+1) C f) (i : I) :
    Bound m C (d f i) := direction h _ (basis_bound i)

private theorem derivative_proj {m : ℕ} (f : P → Fin m → ℝ) (h : ContDiff ℝ ∞ f) (i : I) (k : Fin m) :
    (fun x => d f i x k) = d (fun x => f x k) i := by
  funext x
  have s := ((ContinuousLinearMap.proj (R:=ℝ) k : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
    (h.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : P →L[ℝ] ℝ => L (basis i)) s).symm

/-- The actual encoded jet has a sharp two-derivative cost in these sup
norms; it includes the original rectangular padding and the parameter s. -/
theorem actual_bound (m : ℕ) {C s : ℝ} (hC : 0 ≤ C) (hs : |s| ≤ C)
    (u : P → Fin 3 → ℝ) (v : P → Fin 2 → ℝ)
    (hu : ∀ i, Bound (m+2) C (fun x => u x i)) (hv : ∀ i, Bound (m+2) C (fun x => v x i)) :
    Bound m C (actualJet s u v) := by
  have su := (assemble_pi hC hu).smooth
  have sv := (assemble_pi hC hv).smooth
  have first {q : ℕ} (g : P → Fin q → ℝ) (hg : ContDiff ℝ ∞ g)
      (b : ∀ k, Bound (m+2) C (fun x => g x k)) (i : I) (k : Fin q) :
      Bound (m+1) C (fun x => d g i x k) := by
    rw [derivative_proj g hg]
    exact scalar_deriv (b k) i
  have second {q : ℕ} (g : P → Fin q → ℝ) (hg : ContDiff ℝ ∞ g)
      (b : ∀ k, Bound (m+2) C (fun x => g x k)) (i j : I) (k : Fin q) :
      Bound m C (fun x => d (d g j) i x k) := by
    have sm := (assemble_pi hC (first g hg b j)).smooth
    rw [derivative_proj (d g j) sm]
    exact scalar_deriv (first g hg b j k) i
  apply assemble_prod hC (constant m s (by simpa using hs))
  apply assemble_prod hC
  · apply assemble_pi hC; intro a
    apply assemble_pi hC; intro i
    apply assemble_pi hC; intro k
    fin_cases a
    · exact (first u su hu i k).weaken (by omega)
    · fin_cases k
      · exact (first v sv hv i 0).weaken (by omega)
      · exact (first v sv hv i 1).weaken (by omega)
      · exact constant _ 0 (by simpa using hC)
  · apply assemble_pi hC; intro a
    apply assemble_pi hC; intro i
    apply assemble_pi hC; intro j
    apply assemble_pi hC; intro k
    fin_cases a
    · exact second u su hu i j k
    · fin_cases k
      · exact second v sv hv i j 0
      · exact second v sv hv i j 1
      · exact second v sv hv i j 1

def multiplier (n : ℕ) := (max 1 ‖omega‖)^n * NewtonPointwise.embeddingConstant

theorem single_cutoff (n : ℕ) (T : ℝ) (hT : 1 ≤ T) (f : Field) {B : ℝ}
    (hb : normAt (n+3) (smooth T f) ≤ B) :
    Bound n (multiplier n * B) (realLift T f) := by
  refine ⟨Complex.reCLM.contDiff.comp (lift_smooth _ _),?_⟩
  intro k hk x
  have z := NewtonBackgroundGuard.real_bounded k n T hT f x
  rw [Nat.sub_eq_zero_of_le hk,pow_zero,mul_one] at z
  have pw : ‖omega‖^k ≤ (max 1 ‖omega‖)^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
  have emb : 0 ≤ NewtonPointwise.embeddingConstant := Real.sqrt_nonneg _
  apply z.trans
  rw [←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right pw emb) hb
    (Real.sqrt_nonneg _) (mul_nonneg (by positivity) emb)

theorem finite_sum {ι : Type*} (s : Finset ι) (n : ℕ) (C : ι → ℝ) (f : ι → X → E)
    (h : ∀ i ∈ s, Bound n (C i) (f i)) : Bound n (∑ i ∈ s,C i) (fun x => ∑ i ∈ s,f i x) := by
  refine ⟨ContDiff.sum (fun i hi => (h i hi).smooth),?_⟩
  intro k hk x
  rw [iteratedFDeriv_sum (fun i hi => (h i hi).smooth.of_le (finite_le k)),Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).size k hk x)

private theorem d_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (u v : P → Y)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : I) : d (u+v) i=d u i+d v i := by
  funext x
  change fderiv ℝ (fun y => u y+v y) x (basis i) = _
  rw [fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
  rfl

/-- Exact addition at the stage orbit, before the smooth rational coefficient
map is evaluated. This covers both the scaling parameter and the padded slots. -/
theorem actual_add (s : ℝ) (p u : P → Fin 3 → ℝ) (q v : P → Fin 2 → ℝ)
    (hp : ContDiff ℝ ∞ p) (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (hv : ContDiff ℝ ∞ v) (x : P) :
    actualJet s (p+u) (q+v) x = actualJet 0 p q x+actualJet s u v x := by
  have df {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : P → Y) (hf : ContDiff ℝ ∞ f) (i : I) :
      ContDiff ℝ ∞ (d f i) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have dd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : P → Y)
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : I) :
      d (d (f+g) j) i = d (d f j) i+d (d g j) i := by
    rw [d_sum f g hf hg j]
    exact d_sum _ _ (df f hf j) (df g hg j) i
  refine Prod.ext (zero_add s).symm (Prod.ext ?_ ?_)
  · funext a i k
    fin_cases a
    · exact congrFun (congrFun (d_sum p u hp hu i) x) k
    · fin_cases k <;> simp [actualJet,d_sum q v hq hv i]
  · funext a i j k
    fin_cases a
    · exact congrFun (congrFun (dd p u hp hu i j) x) k
    · fin_cases k <;> simp [actualJet,dd q v hq hv i j]

#print axioms actual_bound
#print axioms single_cutoff
#print axioms actual_add
end
end Schlafli.FourierRawJetBounds
