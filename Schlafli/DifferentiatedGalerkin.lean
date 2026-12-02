import Schlafli.PhysicalProjectionMass

namespace Schlafli.DifferentiatedGalerkin
open Set MeasureTheory UnitAddTorus PhysicalGalerkin FilteredEvolution
open TorusEvolutionEnergy GalerkinCoercivity FiniteHilbertEnergy
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def multiplier {W : Finset Mode} (q : Mode → ℂ) (u : State W) : State W :=
  fun p => q p.2 * u p

theorem damp_commute {W : Finset Mode} (σ : Mode → ℝ) (q : Mode → ℂ) (u : State W) :
    damp σ (multiplier q u) = multiplier q (damp σ u) := by
  funext p; simp [damp,multiplier,mul_left_comm]

theorem actual_derivative {W : Finset Mode} (u : State W) (i : Comps) (j : Fin 2) :
    synth (multiplier (fun k => mult k j) u) i = part u i j := by
  simp [synth,multiplier,part,smul_smul,mul_comm]

theorem coeff_wave (f : Field) (k n : Mode) :
    coeff n (f * mFourier k) = coeff (n-k) f := by
  simp only [coeff_integral,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-n) x * (f x * mFourier k x) = mFourier (-(n-k)) x * f x
  rw [show -(n-k)= -n+k by abel,mFourier_add]
  ring

def entry (A : Fin 2 → Block) (B : Block) (i j : Comps) (n k : Mode) : ℂ :=
  coeff (n-k) (B i j) + (mult k 0 * coeff (n-k) (A 0 i j) + mult k 1 * coeff (n-k) (A 1 i j))

theorem coefficient_column (A : Fin 2 → Block) (B : Block) (i j : Comps) (n k : Mode) :
    coeff n (column A B i j k) = entry A B i j n k := by
  simp only [column,entry,map_add,Algebra.mul_smul_comm,map_smul,coeff_wave,smul_eq_mul]

theorem velocity_explicit {W : Finset Mode} (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block)
    (u : State W) (i : Pair W) :
    velocity σ A B u i = ∑ k : Pair W,
      ((σ i.2 : ℝ):ℂ)*((σ k.2 : ℝ):ℂ)*entry A B i.1 k.1 i.2 k.2*u k := by
  simp only [velocity,rhs_columns,map_sum,map_smul,coefficient_column,smul_eq_mul,damp,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

def comm {W : Finset Mode} (q : Mode → ℂ) (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block)
    (u : State W) : State W := fun i => ∑ k : Pair W,
      ((σ i.2 : ℝ):ℂ)*((σ k.2 : ℝ):ℂ)*(q i.2-q k.2)*entry A B i.1 k.1 i.2 k.2*u k

theorem split {W : Finset Mode} (q : Mode → ℂ) (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block)
    (u g : State W) : multiplier q (velocity σ A B u + g) =
      velocity σ A B (multiplier q u) + (comm q σ A B u + multiplier q g) := by
  funext i
  simp only [multiplier,Pi.add_apply,mul_add,velocity_explicit,Finset.mul_sum,comm]
  rw [←add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro k _; ring

theorem differentiated {W : Finset Mode} {u : ℝ → State W} {g : State W}
    {I : Set ℝ} {t : ℝ} (q : Mode → ℂ) (σ : Mode → ℝ) (A : Fin 2 → Block) (B : Block)
    (du : HasDerivWithinAt u (velocity σ A B (u t)+g) I t) :
    HasDerivWithinAt (fun r => multiplier q (u r))
      (velocity σ A B (multiplier q (u t)) + (comm q σ A B (u t)+multiplier q g)) I t := by
  rw [←split]
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact (((ContinuousLinearMap.proj (R:=ℝ) i : State W →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivWithinAt t du).const_mul _

private theorem mass_cont {W : Finset Mode} {I : Set ℝ} (g : ℝ → State W)
    (hg : ∀ i, ContinuousOn (fun r => g r i) I) :
    ContinuousOn (fun r => mass (positions W) (blocks (g r))) I := by
  apply continuousOn_finset_sum; intro m hm
  apply ContinuousOn.pow; apply ContinuousOn.norm
  unfold blocks
  split_ifs with h
  · exact liftBlock.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => hg (i,_))
  · exact continuousOn_const

/-- The very same Galerkin solution obeys the energy bound for every multiplier, with the
actual coefficient commutator as the extra forcing. No independent differentiated ODE is solved. -/
theorem energy {a b : ℝ} (W : Finset Mode) (q : Mode → ℂ) (σ : Mode → ℝ)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (u g : ℝ → State W)
    (ua : ∀ j p k, ContinuousOn (fun t => A t j p k) (Icc a b))
    (ub : ∀ p k, ContinuousOn (fun t => B t p k) (Icc a b))
    (uc : ∀ k, ContinuousOn (fun t => u t k) (Icc a b))
    (gc : ∀ k, ContinuousOn (fun t => g t k) (Icc a b))
    (du : ∀ t ∈ Icc a b, HasDerivWithinAt u (velocity σ (A t) (B t) (u t)+g t) (Icc a b) t)
    (S D : ℝ → Kernel Hilbert) {c M G H : ℝ}
    (hc : 0 < c) (hm : 0 ≤ M) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (coerce : ∀ r ∈ Icc a b, ∀ z : State W, c*mass (positions W) (blocks z) ≤
      quadratic (positions W) (blocks z) (applyK (positions W) (S r) (blocks z)))
    (bounded : ∀ r ∈ Icc a b, ∀ z, mass (positions W) (applyK (positions W) (S r) z)
      ≤ M^2*mass (positions W) z)
    (dt : ∀ r ∈ Icc a b, ∀ z : State W, quadratic (positions W) (blocks z)
      (applyK (positions W) (D r) (blocks z)) ≤ G*mass (positions W) (blocks z))
    (principal : ∀ r ∈ Icc a b, ∀ z : State W,
      spatialRate (positions W) (S r) (blocks z) (blocks (velocity σ (A r) (B r) z))
        ≤ H*mass (positions W) (blocks z))
    (hs : ∀ r ∈ Icc a b, ∀ m ∈ positions W, ∀ k ∈ positions W,
      HasDerivWithinAt (fun t => (S t m k).restrictScalars ℝ) ((D r m k).restrictScalars ℝ) (Icc a b) r)
    (t : ℝ) (ht : t ∈ Icc a b) :
    let v := fun r => multiplier q (u r)
    let F := fun r => comm q σ (A r) (B r) (u r)+multiplier q (g r)
    let K := (H+G+M)/c
    c*mass (positions W) (blocks (v t)) ≤ Real.exp (K*(t-a)) * quadratic (positions W) (blocks (v a))
      (applyK (positions W) (S a) (blocks (v a))) +
      ∫ r in a..t, Real.exp (K*(t-r))*(M*mass (positions W) (blocks (F r))) := by
  dsimp only
  apply uniform (positions W) S D _ _ _ hc hm hG hH
    (fun r hr => coerce r hr _) bounded (fun r hr => dt r hr _) (fun r hr => principal r hr _) hs
    (fun r hr => blocks_deriv _ _ _ (differentiated q σ _ _ (du r hr))) _ t ht
  apply mass_cont
  intro i
  apply ContinuousOn.add
  · apply continuousOn_finset_sum; intro k _
    apply ContinuousOn.mul _ (uc k)
    apply continuousOn_const.mul
    exact ((coeff _).continuous.comp_continuousOn (ub _ _)).add
      ((continuousOn_const.mul ((coeff _).continuous.comp_continuousOn (ua 0 _ _))).add
        (continuousOn_const.mul ((coeff _).continuous.comp_continuousOn (ua 1 _ _))))
  · exact continuousOn_const.mul (gc i)

#print axioms coefficient_column
#print axioms differentiated
#print axioms energy
end
end Schlafli.DifferentiatedGalerkin
