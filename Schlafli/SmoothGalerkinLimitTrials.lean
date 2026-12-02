import Schlafli.SmoothGalerkinLimitPDE

namespace Schlafli.SmoothGalerkinLimitTrials
open Set Filter UnitAddTorus MeasureTheory PhysicalGalerkin FilteredEvolution TorusEvolutionEnergy SmoothGalerkinLimit
open BoundedContinuousFunction
open scoped Topology NNReal
noncomputable section
def extend {W : Finset Mode} (v : State W) (i : Comps) (k : Mode) : ℂ :=
  if h : k ∈ W then v (i,⟨k,h⟩) else 0

def trace {a b : ℝ} {W : Finset Mode} (u : ℝ → State W) (c : ContinuousOn u (Icc a b))
    (i : Comps) (k : Mode) : Trace a b :=
  .mkOfCompact ⟨fun r => extend (u r.val) i k, by
    unfold extend
    split
    · exact (continuous_apply _).comp (continuousOn_iff_continuous_restrict.mp c)
    · exact continuous_const⟩

def Sobolev {a b : ℝ} (W : ℕ → Finset Mode) (u : ∀ n, ℝ → State (W n)) : Prop :=
  ∀ s : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ n t, t ∈ Icc a b → ∀ i,
    (∑ k : W n, (‖u n t (i,k)‖*growth k.val^s)^2) ≤ R^2

theorem point_bound {a b : ℝ} {W : ℕ → Finset Mode} {u : ∀ n, ℝ → State (W n)}
    (h : Sobolev (a:=a) (b:=b) W u) (s : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n t, t ∈ Icc a b → ∀ i (k : W n), ‖u n t (i,k)‖*growth k.val^s ≤ R := by
  obtain ⟨R,hr,bound⟩ := h s
  refine ⟨R,hr,fun n t ht i k => ?_⟩
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (growth_pos _).le _)) hr).mp
  exact (Finset.single_le_sum (f:=fun p : W n => (‖u n t (i,p)‖*growth p.val^s)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans (bound n t ht i)

theorem trace_bound {a b : ℝ} {W : ℕ → Finset Mode} (u : ∀ n, ℝ → State (W n))
    (c : ∀ n, ContinuousOn (u n) (Icc a b)) (h : Sobolev (a:=a) (b:=b) W u) (s : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n i k, ‖trace (u n) (c n) i k‖*growth k^s ≤ R := by
  obtain ⟨R,hr,bound⟩ := point_bound h s
  refine ⟨R,hr,fun n i k => ?_⟩
  rw [← le_div_iff₀ (pow_pos (growth_pos k) s)]
  apply (BoundedContinuousFunction.norm_le (div_nonneg hr (pow_nonneg (growth_pos k).le s))).mpr
  intro t
  change ‖extend (u n t.val) i k‖ ≤ _
  by_cases hk : k ∈ W n
  · rw [extend,dif_pos hk,le_div_iff₀ (pow_pos (growth_pos k) s)]
    exact bound n t.val t.property i ⟨k,hk⟩
  · simp only [extend,dif_neg hk,norm_zero]; exact div_nonneg hr (pow_nonneg (growth_pos k).le _)

def radius := ∑' k : Mode, ((growth k)^3)⁻¹

theorem block_bound (W : Finset Mode) (u : W → ℂ) (q σ : Mode → ℂ) {s : ℕ} {C R : ℝ}
    (hc : 0 ≤ C) (hr : 0 ≤ R) (hs : ∀ k ∈ W, ‖σ k‖ ≤ 1)
    (hq : ∀ k, ‖q k‖ ≤ C*growth k^s) (hu : ∀ k : W, ‖u k‖*growth k.val^(s+3) ≤ R) :
    ‖∑ k : W, (σ k.val*u k*q k.val) • mFourier k.val‖ ≤ (C*R)*radius := by
  have est (k : W) : ‖(σ k.val*u k*q k.val) • mFourier k.val‖ ≤ (C*R)*((growth k.val)^3)⁻¹ := by
    rw [norm_smul (σ k.val*u k*q k.val) (mFourier k.val),mFourier_norm,mul_one,norm_mul,norm_mul]
    have e := (mul_le_mul_of_nonneg_right (hs k.val k.property) (norm_nonneg (u k))).trans_eq (one_mul _)
    refine (mul_le_mul e (hq k.val) (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (growth_pos _) _)]
    have hh := mul_le_mul_of_nonneg_left (hu k) hc
    rw [pow_add] at hh
    nlinarith only [hh]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => est k)).trans ?_)
  rw [Finset.univ_eq_attach,Finset.sum_attach W (fun k => C*R*((growth k)^3)⁻¹)]
  have ss := growth_summable.mul_left (C*R)
  exact (ss.sum_le_tsum _ (fun k _ => mul_nonneg (mul_nonneg hc hr) (inv_nonneg.mpr (pow_nonneg (growth_pos _).le _)))).trans_eq
    (tsum_mul_left : (∑' k : Mode,(C*R)*((growth k)^3)⁻¹)=(C*R)*radius)

theorem multi_bound (k : Mode) (j : Fin 2) : ‖mult k j‖ ≤ (2*Real.pi)*growth k := by
  have hh : |(k j:ℝ)| ≤ growth k := by
    unfold growth
    rw [←Int.cast_abs,←Int.cast_natAbs]
    fin_cases j
    · exact le_trans (Nat.cast_le.mpr (le_max_left (k 0).natAbs (k 1).natAbs)) (by linarith)
    · exact le_trans (Nat.cast_le.mpr (le_max_right (k 0).natAbs (k 1).natAbs)) (by linarith)
  have n : ‖(k j:ℂ)‖ = |(k j:ℝ)| := Complex.norm_intCast _
  simp only [mult,norm_mul,Complex.norm_two,Complex.norm_real,Complex.norm_I,mul_one,n,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- A fixed fourth spatial Sobolev bound already controls the physical
density and both actual first derivatives of the filtered polynomial uniformly
in time, point and dimension of the trial space. -/
theorem controlled {a b : ℝ} {W : ℕ → Finset Mode} (u : ∀ n, ℝ → State (W n))
    (σ : ℕ → Mode → ℝ) (hs : ∀ n, ∀ k ∈ W n, |σ n k| ≤ 1) (h : Sobolev (a:=a) (b:=b) W u) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n t, t ∈ Icc a b → ∀ i,
      ‖synth (damp (σ n) (u n t)) i‖ ≤ R ∧ ∀ j, ‖part (damp (σ n) (u n t)) i j‖ ≤ R := by
  obtain ⟨V,hv,base⟩ := point_bound h 3
  obtain ⟨D,hd,der⟩ := point_bound h 4
  have nn : 0 ≤ radius := tsum_nonneg (fun k => inv_nonneg.mpr (pow_nonneg (growth_pos _).le _))
  refine ⟨max (V*radius) ((2*Real.pi*D)*radius),le_max_of_le_left (mul_nonneg hv nn),?_⟩
  intro n t ht i
  have cast (k : Mode) (hk : k ∈ W n) : ‖(σ n k:ℂ)‖ ≤ 1 := by simpa using hs n k hk
  constructor
  · apply le_trans _ (le_max_left _ _)
    simpa [synth,damp] using block_bound (W n) (fun k => u n t (i,k)) (fun _ => 1)
      (fun k => (σ n k:ℂ)) (s:=0) (C:=1) (by norm_num) hv cast (fun _ => by simp) (base n t ht i)
  · intro j
    apply le_trans _ (le_max_right _ _)
    simpa [part,damp,smul_smul] using block_bound (W n) (fun k => u n t (i,k)) (fun k => mult k j)
      (fun k => (σ n k:ℂ)) (s:=1) (by positivity) hd cast (fun k => by simpa using multi_bound k j) (der n t ht i)

theorem rhs_bound {a b : ℝ} (W : ℕ → Finset Mode) (u : ∀ n, ℝ → State (W n))
    (σ : ℕ → Mode → ℝ) (hs : ∀ n, ∀ k ∈ W n, |σ n k| ≤ 1) (h : Sobolev (a:=a) (b:=b) W u)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    {P : ℝ} (hP : 0 ≤ P)
    (hA : ∀ t ∈ Icc a b, ∀ j i k, ‖A t j i k‖ ≤ P)
    (hB : ∀ t ∈ Icc a b, ∀ i k, ‖B t i k‖ ≤ P) (hf : ∀ t ∈ Icc a b, ∀ i, ‖f t i‖ ≤ P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n t, t ∈ Icc a b → ∀ i,
      ‖rhs (A t) (B t) (damp (σ n) (u n t)) i + f t i‖ ≤ L := by
  obtain ⟨R,hR,bd⟩ := controlled u σ hs h
  refine ⟨9*(P*R)+P,by positivity,fun n t ht i => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ (hf t ht i))
  unfold rhs
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Comps, (P*R+(P*R+P*R)) := by
      apply Finset.sum_le_sum; intro j _
      have m (x y : Field) (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ R) : ‖x*y‖ ≤ P*R :=
        (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hP)
      refine (norm_add_le _ _).trans (add_le_add (m _ _ (hB t ht i j) (bd n t ht j).1) ?_)
      exact (norm_add_le _ _).trans (add_le_add (m _ _ (hA t ht 0 i j) ((bd n t ht j).2 0))
        (m _ _ (hA t ht 1 i j) ((bd n t ht j).2 1)))
    _ = _ := by simp [Comps]; ring

/-- Every Fourier-mode time modulus is derived from the actual finite ODE.
It uses the fourth-order energy bound, never an estimate on time derivatives
of the unknown solution. -/
theorem time_control {a b : ℝ} (W : ℕ → Finset Mode) (u : ∀ n, ℝ → State (W n))
    (σ : ℕ → Mode → ℝ) (hs : ∀ n, ∀ k ∈ W n, |σ n k| ≤ 1)
    (G : ℕ → ℝ → Comps → Field) (c : ∀ n, ContinuousOn (u n) (Icc a b))
    (ode : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (u n)
      (fun i => (σ n i.2.val : ℂ)*coeff i.2.val (G n t i.1)) (Icc a b) t)
    {L : ℝ} (hL : 0 ≤ L) (bound : ∀ n t, t ∈ Icc a b → ∀ i, ‖G n t i‖ ≤ L) :
    ∃ Q : Index → ℝ≥0, ∀ n k, LipschitzWith (Q k) (trace (u n) (c n) k.1 k.2) := by
  let Q (p : Index) : ℝ≥0 := ⟨‖coeff p.2‖*L,mul_nonneg (norm_nonneg (coeff p.2)) hL⟩
  refine ⟨Q,fun n ⟨i,k⟩ => ?_⟩
  by_cases h : k ∈ W n
  · have d (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun r => u n r (i,⟨k,h⟩))
        ((σ n k : ℂ)* coeff k (G n t i)) (Icc a b) t :=
      ((ContinuousLinearMap.proj (R:=ℝ) (i,(⟨k,h⟩ : W n)) : State (W n) →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t (ode n t ht)
    have bd (t : ℝ) (ht : t ∈ Icc a b) : ‖(σ n k:ℂ)* coeff k (G n t i)‖₊ ≤ Q (i,k) := by
      change ‖(σ n k:ℂ)* coeff k (G n t i)‖ ≤ ‖coeff k‖*L
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_right (hs n k h) (norm_nonneg _)).trans_eq (one_mul _)).trans
        (((coeff k).le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound n t ht i) (norm_nonneg _)))
    have lip := (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le d bd
    change LipschitzWith (Q (i,k)) (fun r : Icc a b => extend (u n r.val) i k)
    simpa [extend,h,Set.restrict] using lip.to_restrict
  · have zero : (trace (u n) (c n) i k : Time a b → ℂ) = fun _ => 0 := by funext x; simp [trace,extend,h]
    rw [zero]; exact LipschitzWith.const' 0

#print axioms time_control
#print axioms rhs_bound
#print axioms controlled
end
end Schlafli.SmoothGalerkinLimitTrials