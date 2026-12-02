import Schlafli.FilteredEvolution
import Schlafli.FiniteHilbertEnergy

namespace Schlafli.TorusEvolutionEnergy
open Set MeasureTheory UnitAddTorus PhysicalGalerkin FilteredEvolution CutoffCommutator GalerkinCoercivity
open scoped BigOperators
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem char_coeff (k n : Mode) : coeff k (mFourier n) = if n=k then 1 else 0 := by
  change innerSL ℂ (mFourierBasis k) (mFourierLp 2 n) = _
  rw [innerSL_apply, ← HilbertBasis.repr_apply_apply]
  rw [show mFourierLp 2 n = mFourierBasis n by simp only [coe_mFourierBasis],HilbertBasis.repr_self]
  simp [lp.single_apply,Pi.single_apply,eq_comm]

private theorem recover (W : Finset Mode) (v : State W) (i : Comps) (n : W) :
    coeff n.val (synth v i) = v (i,n) := by
  classical
  unfold synth
  rw [map_sum,Finset.sum_eq_single n]
  · simp [char_coeff,map_smul]
  · intro b _ h; have hne : b.val ≠ n.val := by exact fun e => h (Subtype.ext e)
    simp [map_smul,char_coeff,hne]
  · simp

theorem amplitudes {a b : ℝ} (hab : a < b) (W : Finset Mode) (σ : Mode → ℝ)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc a b))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b)) (x₀ : State W) :
    ∃ u : ℝ → State W, u a = x₀ ∧ ContDiffOn ℝ Order u (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (fun i => (σ i.2.val : ℂ) *
        coeff i.2.val (rhs (A t) (B t) (damp σ (u t)) i.1 + f t i.1)) (Icc a b) t := by
  obtain ⟨u,ua,sm,phys⟩ := FilteredEvolution.finite hab W σ A B f ha hb hf x₀
  refine ⟨u,ua,sm,fun t ht => ?_⟩
  let p := derivWithin u (Icc a b) t
  have dp : HasDerivWithinAt u p (Icc a b) t :=
    (sm.differentiableOn (by simp [Order]) t ht).hasDerivWithinAt
  let v (i : Pair W) := (σ i.2.val : ℂ) * coeff i.2.val
    (rhs (A t) (B t) (damp σ (u t)) i.1 + f t i.1)
  have eq (i : Comps) : synth p i = synth v i := by
    ext z
    have d (n : W) : HasDerivWithinAt (fun r => u r (i,n)) (p (i,n)) (Icc a b) t :=
      ((ContinuousLinearMap.proj (R:=ℝ) (i,n) : State W →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t dp
    have ds : HasDerivWithinAt (fun r => synth (u r) i z) (synth p i z) (Icc a b) t := by
      simpa [synth,ContinuousMap.sum_apply] using HasDerivWithinAt.sum
        (u:=Finset.univ) (fun (n : W) _ => (d n).mul_const (mFourier n.val z))
    exact (ds.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans ((phys t ht i z).derivWithin (uniqueDiffOn_Icc hab t ht))
  have pv : p=v := by
    funext i
    simpa only [recover] using congrArg (coeff i.2.val) (eq i.1)
  change HasDerivWithinAt u v (Icc a b) t
  rw [← pv]; exact dp

abbrev Hilbert := SpatialAdjoint.Hilbert
def mode (m : Freq) : Mode := ![m.1,m.2]
def pair (k : Mode) : Freq := (k 0,k 1)
def positions (W : Finset Mode) := W.image pair
def liftBlock : (Comps → ℂ) →L[ℝ] Hilbert :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Comps => ℂ)).symm.toContinuousLinearMap
def blocks {W : Finset Mode} (u : State W) (m : Freq) : Hilbert :=
  if h : mode m ∈ W then liftBlock (fun i => u (i,⟨mode m,h⟩)) else 0

def velocity {W : Finset Mode} (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block) (u : State W) :
    State W := fun i => (σ i.2.val : ℂ)*coeff i.2.val (rhs A B (damp σ u) i.1)
def force {W : Finset Mode} (σ : Mode → ℝ) (f : Comps → Field) : State W :=
  fun i => (σ i.2.val : ℂ)*coeff i.2.val (f i.1)

private theorem mode_pair (m : Mode) : mode (pair m)=m := by ext i; fin_cases i <;> rfl

theorem blocks_deriv {a b t : ℝ} {W : Finset Mode} (u : ℝ → State W) (v f : State W)
    (du : HasDerivWithinAt u (v+f) (Icc a b) t) : ∀ k ∈ positions W,
    HasDerivWithinAt (fun r => blocks (u r) k) ((blocks v+blocks f) k) (Icc a b) t := by
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
  simp only [blocks,mode_pair,dif_pos hj,Pi.add_apply]
  have dp (i : Comps) : HasDerivWithinAt (fun r => u r (i,⟨j,hj⟩))
    (v (i,⟨j,hj⟩)+f (i,⟨j,hj⟩)) (Icc a b) t :=
    by exact ((ContinuousLinearMap.proj (R:=ℝ) (i,(⟨j,hj⟩ : W)) : State W →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t du
  rw [← map_add]
  exact liftBlock.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.mpr dp)

private theorem force_cont {a b : ℝ} (W : Finset Mode) (σ : Mode → ℝ)
    (f : ℝ → Comps → Field) (hf : ∀ i, ContinuousOn (fun t => f t i) (Icc a b)) :
    ContinuousOn (fun r => mass (positions W) (blocks (force (W:=W) σ (f r)))) (Icc a b) := by
  apply continuousOn_finset_sum
  intro m hm
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
  simp only [blocks,mode_pair,dif_pos hj]
  apply liftBlock.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_const.mul ((coeff j).continuous.comp_continuousOn (hf i))

/-- The smooth physical double-cutoff IVP and its uniform-in-window energy
estimate belong to the same solution. Only coefficient form bounds enter. -/
theorem stable {a b : ℝ} (hab : a < b) (W : Finset Mode) (σ : Mode → ℝ)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p q, ContDiffOn ℝ Order (fun t => A t j p q) (Icc a b))
    (hb : ∀ p q, ContDiffOn ℝ Order (fun t => B t p q) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Icc a b)) (x₀ : State W)
    (S D : ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0 < c) (hm : 0 ≤ M) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (coerce : ∀ r ∈ Icc a b, ∀ z : State W, c*mass (positions W) (blocks z) ≤
      quadratic (positions W) (blocks z) (FiniteHilbertEnergy.applyK (positions W) (S r) (blocks z)))
    (bounded : ∀ r ∈ Icc a b, ∀ z, mass (positions W) (FiniteHilbertEnergy.applyK (positions W) (S r) z)
      ≤ M^2*mass (positions W) z)
    (dt : ∀ r ∈ Icc a b, ∀ z : State W, quadratic (positions W) (blocks z)
      (FiniteHilbertEnergy.applyK (positions W) (D r) (blocks z)) ≤ G*mass (positions W) (blocks z))
    (principal : ∀ r ∈ Icc a b, ∀ z : State W,
      FiniteHilbertEnergy.spatialRate (positions W) (S r) (blocks z)
        (blocks (velocity σ (A r) (B r) z)) ≤ H*mass (positions W) (blocks z))
    (hs : ∀ r ∈ Icc a b, ∀ m ∈ positions W, ∀ k ∈ positions W,
      HasDerivWithinAt (fun t => (S t m k).restrictScalars ℝ) ((D r m k).restrictScalars ℝ) (Icc a b) r) :
    ∃ u : ℝ → State W, u a = x₀ ∧ ContDiffOn ℝ Order u (Icc a b) ∧
      (∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r) + force σ (f r)) (Icc a b) r) ∧
      ∀ t ∈ Icc a b, let K := (H+G+M)/c
        c*mass (positions W) (blocks (u t)) ≤ Real.exp (K*(t-a)) * quadratic (positions W) (blocks x₀)
          (FiniteHilbertEnergy.applyK (positions W) (S a) (blocks x₀)) +
          ∫ r in a..t, Real.exp (K*(t-r))*(M*mass (positions W) (blocks (force (W:=W) σ (f r)))) := by
  obtain ⟨u,ua,sm,du⟩ := amplitudes hab W σ A B f ha hb hf x₀
  have hu (r) (hr : r ∈ Icc a b) : HasDerivWithinAt u
      (velocity σ (A r) (B r) (u r) + force σ (f r)) (Icc a b) r := by
    simpa [velocity,force,map_add,mul_add,Pi.add_def] using du r hr
  refine ⟨u,ua,sm,hu,fun t ht => ?_⟩
  have h := FiniteHilbertEnergy.uniform (positions W) S D (fun r => blocks (u r))
    (fun r => blocks (velocity σ (A r) (B r) (u r))) (fun r => blocks (force (W:=W) σ (f r))) hc hm hG hH
    (fun r hr => coerce r hr _) bounded (fun r hr => dt r hr _) (fun r hr => principal r hr _) hs
    (fun r hr => blocks_deriv u _ _ (hu r hr)) (force_cont W σ f (fun i => (hf i).continuousOn)) t ht
  simpa only [ua] using h

#print axioms stable
#print axioms amplitudes
#print axioms blocks_deriv
end
end Schlafli.TorusEvolutionEnergy
