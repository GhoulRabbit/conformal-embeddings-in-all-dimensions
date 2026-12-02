import Schlafli.DifferentiatedGalerkinSharpClosed
import Schlafli.DifferentiatedGalerkinSharpBounds
import Schlafli.DifferentiatedGalerkinTrace

namespace Schlafli.DifferentiatedGalerkinSharpTrace
open PhysicalGalerkin FilteredEvolution TorusEvolutionEnergy DifferentiatedGalerkin DifferentiatedGalerkinTame
open DifferentiatedGalerkinClosed DifferentiatedGalerkinData DifferentiatedGalerkinSharp DifferentiatedGalerkinSharpBounds
open UnitAddTorus MeasureTheory SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPDE SmoothGalerkinLimitPhysical
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem char_coeff (k n : Mode) : coeff k (mFourier n) = if n=k then 1 else 0 := by
  change innerSL ℂ (mFourierBasis k) (mFourierLp 2 n) = _
  rw [innerSL_apply, ← HilbertBasis.repr_apply_apply]
  rw [show mFourierLp 2 n = mFourierBasis n by simp only [coe_mFourierBasis],HilbertBasis.repr_self]
  simp [lp.single_apply,Pi.single_apply,eq_comm]

private theorem recover {W : Finset Mode} (u : State W) (i : Comps) (k : Mode) :
    coeff k (synth u i) = SmoothGalerkinLimitTrials.extend u i k := by
  classical
  unfold synth SmoothGalerkinLimitTrials.extend; rw [map_sum]
  by_cases h : k ∈ W
  · rw [dif_pos h,Finset.sum_eq_single (⟨k,h⟩ : W)]
    · simp [char_coeff,map_smul]
    · intro b _ hb
      have ne : b.val ≠ k := fun e => hb (Subtype.ext e)
      simp [map_smul,char_coeff,ne]
    · simp
  · rw [dif_neg h]; apply Finset.sum_eq_zero; intro b _
    have ne : b.val≠k := fun e => h (e ▸ b.property)
    simp [map_smul,char_coeff,ne]

theorem restricted {W : Finset Mode} (u : State W) (i : Comps) (m : ℕ) (O : Finset Mode) :
    ∑ k∈O, smass m (synth u i) k ≤ sobMass m u := by
  classical
  let g (k : Mode) := smass m (synth u i) k
  have eq : ∑ k∈O∩W, g k = ∑ k∈O, g k := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro k hk hh
    have hw : k∉W := fun h => hh (Finset.mem_inter.mpr ⟨hk,h⟩)
    simp [g,smass,recover,SmoothGalerkinLimitTrials.extend,hw]
  change ∑ k∈O, g k ≤ _
  rw [←eq]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : O∩W ⊆ W) (fun _ _ _ => sq_nonneg _)).trans ?_
  have cv : (∑ k : W, g k) = ∑ k∈W, g k := Finset.sum_attach W g
  change (∑ k∈W, g k) ≤ sobMass m u
  rw [←cv,sobMass,mass_sum]
  apply Finset.sum_le_sum; intro k _
  have pos : 0≤rho k := by unfold rho; positivity
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j : Comps => ‖multiplier (sob m) u (j,k)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  simp [g,smass,recover,SmoothGalerkinLimitTrials.extend,k.property,multiplier,sob,Real.norm_eq_abs,abs_of_nonneg pos]

/-- Fatou for the actual infinite vector solution: every finite collection of coefficients
inherits the identical a priori constant and hence the complete Sobolev series is summable. -/
theorem pass {a b : ℝ} (ab : a≤b) {W : ℕ → Finset Mode} (u : ∀ n, ℝ → State (W n))
    (hu : ∀ n, ContinuousOn (u n) (Icc a b)) (φ : ℕ → ℕ) (i : Comps) (m : ℕ) (t : ℝ) (ht : t∈Icc a b) (v : Slab a b)
    (conv : Tendsto (fun n => polynomial (u (φ n)) (hu (φ n)) i (fun _ => 1) (fun _ => 1)) atTop (𝓝 v))
    {c B : ℝ} (hc : 0<c) (bound : ∀ n, c*sobMass m (u n t) ≤ B) :
    Summable (smass m (slice ab v t)) ∧ c*normSq m (slice ab v t) ≤ B := by
  have cf : Tendsto (fun n => synth (u (φ n) t) i) atTop (𝓝 (slice ab v t)) := by
    have h := ((sliceL ab t).tendsto v).comp conv
    apply h.congr
    intro n
    have one {T : Finset Mode} (v : State T) : damp (fun _ => (1:ℝ)) v = v := by funext k; simp [damp]
    simpa only [one,Complex.ofReal_one] using (physical_slice ab (u (φ n)) (hu (φ n)) i (fun _ => 1) t ht).1
  have all (O : Finset Mode) : ∑ k∈O, smass m (slice ab v t) k ≤ B/c := by
    have lim : Tendsto (fun n => ∑ k∈O, smass m (synth (u (φ n) t) i) k) atTop (𝓝 (∑ k∈O, smass m (slice ab v t) k)) :=
      tendsto_finset_sum _ fun k _ => (((((coeff k).continuous.tendsto _).comp cf).norm).const_mul (rho k^m)).pow 2
    apply le_of_tendsto' lim; intro n
    apply (restricted _ _ _ _).trans
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (bound (φ n)))
  have sm := summable_of_sum_le (fun k => sq_nonneg _) all
  have hh := ((le_div_iff₀ hc).mp (le_of_tendsto' sm.hasSum all))
  exact ⟨sm,(mul_comm _ _).trans_le hh⟩

/-- Physical coefficient and source derivatives at one common order. -/
structure AtOrder (m : ℕ) (A : Fin 2 → Block) (B : Block) (f : Comps → Field) (P F : ℝ) : Prop where
  matrices : ∀ j i l, PureBound m (A j i l) P
  lower : ∀ i l, PureBound m (B i l) P
  forcing : ∀ i, PureBound m (f i) F

def bound (a b c M G H : ℝ) (P F : ℕ → ℝ) (d : ℕ) (t : ℝ) :=
  let low := coefficientBound 1 (P 4)
  let mid := DifferentiatedGalerkinData.radius*coefSup 3 (P 3)
  let high := DifferentiatedGalerkinData.radius*coefSup (d+1) (P (d+1))
  let base := DifferentiatedGalerkinSharpClosed.baseBound a b c G H M low mid (forcingSup 3 (F 3))
  gronwallBound 0 ((G+H+M+M*(2*scale d*low))/c)
    (M*(2*(scale d*high*base+forcingSup (d+1) (F (d+1))))) (t-a)

theorem trajectory {a b : ℝ} (W : Finset Mode) (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field) (S D : ℝ → FiniteHilbertEnergy.Kernel Hilbert)
    {c M G H : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H) (P F : ℕ → ℝ)
    (data : ∀ m, 0<m → ∀ r∈Icc a b, AtOrder m (A r) (B r) (f r) (P m) (F m))
    (u : ℝ → State W) (ini : u a=0)
    (eqn : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+TorusEvolutionEnergy.force σ (f r)) (Icc a b) r)
    (t : ℝ) (ht : t∈Icc a b) : c*sobMass (d+1) (u t) ≤ bound a b c M G H P F d t := by
  have nr : 0 ≤ DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  have fn : 0≤forcingSup 3 (F 3) := by unfold forcingSup; positivity
  have pp (m) : 0≤DifferentiatedGalerkinData.radius*coefSup m (P m) := by unfold coefSup; positivity
  have mid (m : ℕ) (hm' : 0<m) (r : ℝ) (hr : r∈Icc a b) := matrix_of_pure m (A r) (B r) (data m hm' r hr).matrices (data m hm' r hr).lower
  apply DifferentiatedGalerkinSharpClosed.zero_data W d S D σ hs A B hc hm hg hh (sq_nonneg _) (pp 3) (pp (d+1)) fn forms _ _ u _ ini eqn _ _ t ht
  · intro r hr
    have low := coefficient_moment 1 (A r) (B r) (data 4 (by decide) r hr).matrices (data 4 (by decide) r hr).lower
    have p : 0≤moment 1 (A r) (B r) := by unfold moment; apply tsum_nonneg; intro k; unfold weighted envelope scalarSize rho; positivity
    exact ⟨low.1,(mid _ (by omega : 0<d+1) r hr).1,pow_le_pow_left₀ p low.2 2,
      mul_le_mul_of_nonneg_left (mid _ (by omega : 0<d+1) r hr).2 nr⟩
  · intro r hr; exact ⟨(mid 3 (by decide) r hr).1,mul_le_mul_of_nonneg_left (mid 3 (by decide) r hr).2 nr⟩
  · exact fun r hr => force_of_pure 3 σ hs (f r) (data _ (by decide) r hr).forcing
  · exact fun r hr => force_of_pure (d+1) σ hs (f r) (data _ (by omega) r hr).forcing

#print axioms trajectory
#print axioms pass
end
end Schlafli.DifferentiatedGalerkinSharpTrace

