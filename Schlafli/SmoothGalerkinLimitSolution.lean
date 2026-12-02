import Schlafli.SmoothGalerkinLimitPhysical

namespace Schlafli.SmoothGalerkinLimitSolution
open Set Filter UnitAddTorus PhysicalGalerkin FilteredEvolution SmoothGalerkinLimit
open SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

private theorem damp_one {W : Finset Mode} (v : State W) : damp (fun _ => (1:ℝ)) v = v := by
  funext k; simp [damp]
private theorem char_coeff (k n : Mode) : coeff k (mFourier n) = if n=k then 1 else 0 := by
  change innerSL ℂ (mFourierBasis k) (mFourierLp 2 n) = _
  rw [innerSL_apply,← HilbertBasis.repr_apply_apply]
  rw [show mFourierLp 2 n = mFourierBasis n by simp only [coe_mFourierBasis],HilbertBasis.repr_self]
  simp [lp.single_apply,Pi.single_apply,eq_comm]

private theorem recover {W : Finset Mode} (v : State W) (i : Comps) (k : Mode) :
    coeff k (synth v i) = extend v i k := by
  classical
  unfold synth extend; rw [map_sum]
  by_cases h : k ∈ W
  · rw [dif_pos h,Finset.sum_eq_single (⟨k,h⟩ : W)]
    · simp [char_coeff,map_smul]
    · intro b _ hb
      have ne : b.val ≠ k := fun e => hb (Subtype.ext e)
      simp [map_smul,char_coeff,ne]
    · simp
  · rw [dif_neg h]; apply Finset.sum_eq_zero; intro b _
    have ne : b.val ≠ k := fun e => h (e ▸ b.property)
    simp [map_smul,char_coeff,ne]

def Rhs {a b : ℝ} (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b)
    (f : Comps → Slab a b) (V : Comps → Slab a b) (D : Fin 2 → Comps → Slab a b) (i : Comps) : Slab a b :=
  (∑ j, (B i j*V j+(A 0 i j*D 0 j+A 1 i j*D 1 j)))+f i

private theorem slice_rhs {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b)
    (f V : Comps → Slab a b) (D : Fin 2 → Comps → Slab a b) (t : ℝ) (i : Comps) :
    slice ab (Rhs A B f V D i) t = (∑ j, (slice ab (B i j) t*slice ab (V j) t+
      (slice ab (A 0 i j) t*slice ab (D 0 j) t+slice ab (A 1 i j) t*slice ab (D 1 j) t)))+slice ab (f i) t := by
  ext x; simp only [Rhs,slice,ContinuousMap.curry_apply,ContinuousMap.sum_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply]
def slabRhs {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Slab a b)
    (B : Comps → Comps → Slab a b) (f : Comps → Slab a b) {W : Finset Mode}
    (u : State W) (t : ℝ) (i : Comps) :=
  rhs (fun j p q => slice ab (A j p q) t) (fun p q => slice ab (B p q) t) u i + slice ab (f i) t

private theorem finite_bound {K : Type*} [Finite K] {a b : ℝ} (z : K → Slab a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ‖z i‖ ≤ M := by
  obtain ⟨M,h⟩ := (Set.finite_range (fun i => ‖z i‖)).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun i => (h (mem_range_self i)).trans (le_max_right _ _)⟩

private theorem input_bound {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Slab a b)
    (B : Comps → Comps → Slab a b) (f : Comps → Slab a b) :
    ∃ P : ℝ, 0 ≤ P ∧ (∀ t j p q, ‖slice ab (A j p q) t‖ ≤ P) ∧
      (∀ t p q, ‖slice ab (B p q) t‖ ≤ P) ∧ ∀ t p, ‖slice ab (f p) t‖ ≤ P := by
  obtain ⟨P,hP,A'⟩ := finite_bound (fun v : Fin 2 × Comps × Comps => A v.1 v.2.1 v.2.2)
  obtain ⟨Q,hQ,B'⟩ := finite_bound (fun v : Comps × Comps => B v.1 v.2)
  obtain ⟨R,hR,f'⟩ := finite_bound f
  have bd (v : Slab a b) (t : ℝ) : ‖slice ab v t‖ ≤ ‖v‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun p => v.norm_coe_le_norm _)
  exact ⟨P+Q+R,by positivity,fun t j p q => (bd _ t).trans ((A' (j,p,q)).trans (by linarith)),
    fun t p q => (bd _ t).trans ((B' (p,q)).trans (by linarith)),
    fun t p => (bd _ t).trans ((f' p).trans (by linarith))⟩

/-- A true C¹ solution of the variable-coefficient initial value problem
with uniform convergence of every polynomial Fourier multiplier on the same
subsequence. The only a priori estimates on the finite solutions are ordinary
spatial Sobolev energies, in finite sums of squares. -/
theorem classical_limit {a b : ℝ} (ab : a ≤ b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, |σ n k| ≤ 1) (off : ∀ n k, k ∉ W n → σ n k=0)
    (approx : ∀ k, Tendsto (fun n => (σ n k:ℂ)) atTop (𝓝 1))
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
    (u : ∀ n, ℝ → State (W n)) (c : ∀ n, ContinuousOn (u n) (Icc a b))
    (ode : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (u n)
      (fun i => (σ n i.2.val:ℂ)*coeff i.2.val (slabRhs ab A B f (damp (σ n) (u n t)) t i.1)) (Icc a b) t)
    (initial : Comps → Field) (ini : ∀ i, Tendsto (fun n => synth (u n a) i) atTop (𝓝 (initial i)))
    (en : Sobolev (a:=a) (b:=b) W u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : Index → Trace a b,
      let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice ab (V i) a=initial i) ∧
      (∀ i t, t ∈ Icc a b → HasDerivWithinAt (slice ab (V i)) (slice ab (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      ∀ i (q : Mode → ℂ) (s : ℕ) (P : ℝ), (∀ k, ‖q k‖ ≤ P*growth k^s) →
        Tendsto (fun n => polynomial (u (φ n)) (c (φ n)) i (fun _ => 1) q) atTop
          (𝓝 (field (fun k => z (i,k)) q)) := by
  obtain ⟨P,hP,ha,hb,hf⟩ := input_bound ab A B f
  obtain ⟨L,hL,bound⟩ := rhs_bound W u σ (fun n k _ => hs n k) en
    (fun t j p q => slice ab (A j p q) t) (fun t p q => slice ab (B p q) t) (fun t p => slice ab (f p) t)
    hP (fun t _ => ha t) (fun t _ => hb t) (fun t _ => hf t)
  obtain ⟨Q,speeds⟩ := time_control W u σ (fun n k _ => hs n k) _ c ode hL bound
  let traces (n : ℕ) (k : Index) : Trace a b := trace (u n) (c n) k.1 k.2
  have rapid : ∀ s : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ n (i : Comps) k, ‖traces n (i,k)‖ * growth k^s ≤ R :=
    trace_bound (a:=a) (b:=b) (W:=W) u c en
  obtain ⟨φ,hφ,z,modal,rawlim⟩ := all_multipliers traces Q speeds rapid
  let pol (n : ℕ) (i : Comps) (j q : Mode → ℂ) := polynomial (u (φ n)) (c (φ n)) i j q
  let F (i : Comps) (q : Mode → ℂ) := field (fun k => z (i,k)) q
  let one : Mode → ℂ := fun _ => 1
  let J (n : ℕ) (k : Mode) := (σ (φ n) k:ℂ)
  let V (i : Comps) := F i one
  let D (j : Fin 2) (i : Comps) := F i (fun k => mult k j)
  have all (i : Comps) (q : Mode → ℂ) (s : ℕ) (P : ℝ) (hq : ∀ k, ‖q k‖ ≤ P*growth k^s) :
      Tendsto (fun n => pol n i one q) atTop (𝓝 (F i q)) :=
    polynomial_limit u c en i q s P hq (fun _ _ => 1) (by simp) (fun _ => tendsto_const_nhds) φ hφ (fun k => z (i,k)) (fun k => modal (i,k))
  have damped (i : Comps) (q : Mode → ℂ) (s : ℕ) (P : ℝ) (hq : ∀ k, ‖q k‖ ≤ P*growth k^s) :
      Tendsto (fun n => pol n i (J n) q) atTop (𝓝 (F i q)) :=
    polynomial_limit u c en i q s P hq (fun n k => (σ n k:ℂ)) (fun n k => by simpa using hs n k)
      approx φ hφ (fun k => z (i,k)) (fun k => modal (i,k))
  have uLim (i : Comps) := all i one 0 1 (fun _ => by simp [one])
  have d0 (i : Comps) := damped i one 0 1 (fun _ => by simp [one])
  have d1 (j : Fin 2) (i : Comps) := damped i (fun k => mult k j) 1 (2*Real.pi) (fun k => by simpa using multi_bound k j)
  let G (n : ℕ) := Rhs A B f (fun i => pol n i (J n) one) (fun j i => pol n i (J n) (fun k => mult k j))
  have gLim (i : Comps) : Tendsto (fun n => G n i) atTop (𝓝 (Rhs A B f V D i)) := by
    apply Tendsto.add _ tendsto_const_nhds
    apply tendsto_finset_sum
    intro j _
    exact (tendsto_const_nhds.mul (d0 j)).add ((tendsto_const_nhds.mul (d1 0 j)).add (tendsto_const_nhds.mul (d1 1 j)))
  have pure (n i t) (ht : t ∈ Icc a b) : slice ab (pol n i one one) t = synth (u (φ n) t) i := by
    simpa only [pol,one,Complex.ofReal_one,damp_one] using (physical_slice ab (u (φ n)) (c (φ n)) i (fun _ => 1) t ht).1
  have R (n t i) (ht : t ∈ Icc a b) : slice ab (G n i) t = slabRhs ab A B f (damp (σ (φ n)) (u (φ n) t)) t i := by
    have ev (k : Comps) := physical_slice ab (u (φ n)) (c (φ n)) k (σ (φ n)) t ht
    unfold G
    rw [slice_rhs]
    unfold pol J one slabRhs rhs
    simp_rw [(ev _).1,(ev _).2]
  refine ⟨φ,hφ,z,?_,?_,?_,all⟩
  · intro i
    have p := ((sliceL ab a).tendsto _).comp (uLim i)
    have p' := p.congr (fun n => pure n i a ⟨le_rfl,ab⟩)
    exact tendsto_nhds_unique p' ((ini i).comp hφ.tendsto_atTop)
  · intro i
    refine (equation ab (fun n => pol n i one one) (fun n => G n i) (V i) _ J
      (fun k => (approx k).comp hφ.tendsto_atTop) (uLim i) (gLim i) ?_).2
    intro n k t ht
    rw [R n t i ht]
    have eq (r) (hr : r ∈ Icc a b) : coeff k (slice ab (pol n i one one) r) = extend (u (φ n) r) i k := by
      rw [pure n i r hr,recover]
    by_cases hk : k ∈ W (φ n)
    · have d := ((ContinuousLinearMap.proj (R:=ℝ) (i,(⟨k,hk⟩ : W (φ n))) :
        State (W (φ n)) →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t (ode (φ n) t ht)
      exact d.congr_of_mem (fun r hr => by simpa [extend,hk] using eq r hr) ht
    · have zz : J n k=0 := by simp [J,off _ _ hk]
      rw [zz,zero_mul]
      exact (hasDerivWithinAt_const (c:=(0:ℂ)) t (Icc a b)).congr_of_mem (fun r hr => by simpa [extend,hk] using eq r hr) ht
  · intro i t x y
    have dn (j : Fin 2) := all i (fun k => mult k j) 1 (2*Real.pi) (fun k => by simpa using multi_bound k j)
    have e (n : ℕ) (d : Fin 2) (x : Space) : pol n i one (fun k => mult k d) (t,x)=part (u (φ n) t.val) i d x := by
      have hh := (physical_slice ab (u (φ n)) (c (φ n)) i (fun _ => 1) t.val t.property).2 d
      have ee := congrArg (fun g : Field => g x) hh
      simpa [slice,pol,one,damp_one,projIcc_of_mem ab t.property] using ee
    have g (n : ℕ) (x : Space) : pol n i one one (t,x)=synth (u (φ n) t.val) i x := by
      have ee := congrArg (fun g : Field => g x) (pure n i t.val t.property)
      simpa [slice,projIcc_of_mem ab t.property] using ee
    constructor
    · apply pass_partial _ _ _ _ (uLim i) (dn 0) t (fun r => point r y) _ x
      intro n r; simp only [g,e]; exact (physical_partials (u (φ n) t.val) i r y).1
    · apply pass_partial _ _ _ _ (uLim i) (dn 1) t (fun r => point x r) _ y
      intro n r; simp only [g,e]; exact (physical_partials (u (φ n) t.val) i x r).2

#print axioms classical_limit
end
end Schlafli.SmoothGalerkinLimitSolution