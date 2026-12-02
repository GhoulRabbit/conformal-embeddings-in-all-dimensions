import Schlafli.NewtonPhysicalCoefficientEstimates
import Schlafli.DifferentiatedGalerkinChartChosen

namespace Schlafli.DifferentiatedGalerkinNewtonGuard
open Set NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail NewtonPointwise
open ConcreteNewtonStage FourierRawJetBounds FourierSeedTube MovingMetricIdentity ThreeMovingPencil
open NewtonStageCoefficientGrowth NewtonPhysicalCoefficientEstimates
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1400000
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time

/-- The accumulated H10 guard buys seven uniformly bounded coordinate derivatives of
the background even if the stage cutoff is arbitrarily large. -/
theorem seven {θ : ℕ→ℝ} (mono : Monotone θ) (ht : ∀ n,1≤θ n) {m : ℕ} (v : FieldFamily m)
    {M : ℝ} (hm : 0≤M) {n : ℕ} (h : Guard θ v M n) (i : Fin m) :
    Bound 7 (cost 5*M) (fun x => reading θ v n x i) := by
  refine ⟨(reading_bound mono ht v hm h 5 i).smooth,?_⟩
  intro k hk x
  have z := NewtonBackgroundGuard.real_bounded k 7 (θ n) (ht n) (ambient θ (fun l => v l i) (n+1)) x
  rw [banded_fixed (ambient_banded mono (fun l => v l i) n),Nat.sub_eq_zero_of_le hk,pow_zero,mul_one] at z
  change ‖iteratedFDeriv ℝ k (fun y => (ambient θ (fun l => v l i) (n+1) (descend y)).re) x‖≤_
  rw [ambient_reproject mono _ n]
  have pow : ‖omega‖^k≤(max 1 ‖omega‖)^7 :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
  exact z.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i) (Real.sqrt_nonneg _)) (pow_nonneg (norm_nonneg _) _)).trans
    ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right pow (Real.sqrt_nonneg _)).trans (le_max_right _ _)) hm)))

/-- The geometric jet already contains the first and second derivatives; five
derivatives of the resulting full bundle remain uniformly bounded. -/
theorem five {η : ℝ} (hn : 0≤η) :
    ∃ C : ℝ, 0≤C ∧ ∀ (i : Sample η) j, j≤5 → ∀ x∈input, ‖iteratedFDeriv ℝ j i.Z x‖≤C := by
  have compact : IsCompact NewtonStageCoefficientGrowth.input := isCompact_closedBall _ _
  choose B bb using fun j : ℕ => compact.exists_bound_of_continuousOn
    ((base_smooth.continuous_iteratedFDeriv (m:=j) (WithTop.coe_le_coe.mpr le_top)).continuousOn)
  let A := ∑ j∈Finset.range 6,|B j|
  have an : 0≤A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have one : 1≤cost 5 := le_max_left _ _
  have hn' := mul_nonneg (zero_le_one.trans one) hn
  refine ⟨A+cost 5*η,add_nonneg an hn',fun i j hj x hx => ?_⟩
  have es := stage_eq i.mono i.ht hn i.s i.u i.v i.w i.hu i.hv
  have bound : Bound 5 (cost 5*η) (delta i.θ i.s i.u i.v i.w i.n) :=
    assemble_prod hn' (actual_bound 5 hn' (i.hs.trans (le_mul_of_one_le_left hn one)) _ _
      (seven i.mono i.ht i.u hn i.hu) (seven i.mono i.ht i.v hn i.hv))
      ((seven i.mono i.ht i.w hn i.hw 0).weaken (by omega))
  change ‖iteratedFDeriv ℝ j (stage i.θ i.s i.u i.v i.w i.n) x‖≤_
  rw [es,iteratedFDeriv_add_apply (base_smooth.of_le (finite_le j)).contDiffAt (bound.smooth.of_le (finite_le j)).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ((bb j x hx).trans ((le_abs_self _).trans ?_)) (bound.size j hj x))
  exact Finset.single_le_sum (f:=fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

/-- Uniform fixed-order estimates for any smooth coefficient read from the true
Newton jet, on any of the compact ranges returned by uniform_raw. -/
theorem fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ} (hn : 0≤η)
    (K : Set Bundle) (comp : IsCompact K) (incl : K⊆NewtonStageCoefficientGrowth.domain)
    (sm : ∀ i : Sample η,ContDiff ℝ ∞ i.Z) (into : ∀ (i : Sample η) x,x∈input → i.Z x∈K)
    (g : Bundle→F) (hg : ContDiffOn ℝ ∞ g NewtonStageCoefficientGrowth.domain) :
    ∃ C : ℝ, 0≤C ∧ ∀ (i : Sample η) j, j≤5 → ∀ x∈input, ‖iteratedFDeriv ℝ j (g∘i.Z) x‖≤C := by
  obtain ⟨A,an,bd⟩ := five hn
  choose Q qb using fun j : ℕ => comp.exists_bound_of_continuousOn
    ((hg.continuousOn_iteratedFDerivWithin (m:=j) (WithTop.coe_le_coe.mpr le_top)
      NewtonStageCoefficientGrowth.domain_open.uniqueDiffOn).mono incl)
  let B := ∑ j∈Finset.range 6,|Q j|
  have bn : 0≤B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let d := max 1 A
  have dn : 1≤d := le_max_left _ _
  let M := fun j : ℕ => (j.factorial:ℝ)*B*d^j
  have mn (j) : 0≤M j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) bn) (pow_nonneg (zero_le_one.trans dn) _)
  refine ⟨∑ j∈Finset.range 6,M j,Finset.sum_nonneg fun j _ => mn j,fun i j j5 x hx => ?_⟩
  let O := i.Z ⁻¹' NewtonStageCoefficientGrowth.domain
  have op : IsOpen O := domain_open.preimage (sm i).continuous
  have xin : x∈O := incl (into i x hx)
  have est := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (s:=O) (t:=NewtonStageCoefficientGrowth.domain)
    hg (sm i).contDiffOn (n:=j) (WithTop.coe_le_coe.mpr le_top) domain_open.uniqueDiffOn op.uniqueDiffOn
    (fun _ h => h) xin (C:=B) (D:=d)
    (fun k kj => (qb k (i.Z x) (into i x hx)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun k => |Q k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))))
    (fun k hk kj => by rw [iteratedFDerivWithin_of_isOpen k op xin]
                       exact (bd i k (kj.trans j5) x hx).trans ((le_max_right _ _).trans (le_self_pow₀ dn (by omega))))
  rw [iteratedFDerivWithin_of_isOpen j op xin] at est
  exact est.trans (Finset.single_le_sum (f:=M) (fun j _ => mn j) (Finset.mem_range.mpr (by omega)))

#print axioms fixed
end
end Schlafli.DifferentiatedGalerkinNewtonGuard
