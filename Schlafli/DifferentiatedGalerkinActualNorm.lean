import Schlafli.DifferentiatedGalerkinTimeIntegral

namespace Schlafli.DifferentiatedGalerkinActualNorm
open Set PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin DifferentiatedGalerkinTame
open DifferentiatedGalerkinClosed DifferentiatedGalerkinData DifferentiatedGalerkinSharpBounds
open DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinSobolev DifferentiatedGalerkinLimit
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE
open SmoothGalerkinLimitSolution FilteredEvolution Filter
open scoped Topology
noncomputable section

/-- Continuity of the genuine squared Sobolev norm. The spare regularity is used only
in the dominated-convergence proof, and does not enter the value of the bound. -/
theorem norm_cont {a b P : ℝ} (m : ℕ) (v : ℝ → Field) (cv : ContinuousOn v (Icc a b))
    (pure : ∀ r∈Icc a b, PureBound (m+3) (v r) P) :
    ContinuousOn (fun r => normSq m (v r)) (Icc a b) := by
  let C := (3:ℝ)^(m+3)*P
  apply continuousOn_tsum (f:=fun k r => smass m (v r) k) (u:=fun k => C^2*decay k)
  · intro k
    exact (continuousOn_const.mul (((coeff k).continuous.comp_continuousOn cv).norm)).pow 2
  · exact decaySummable.mul_left _
  intro k r hr
  have rd : 0≤rho k := by unfold rho; positivity
  have dn : 0≤decay k := FourierSchur.latticeWeight_nonneg _ _
  have du : decay k≤1 := by
    unfold decay FourierSchur.latticeWeight
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    apply one_le_pow₀
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have upper : rho k^m*‖coeff k (v r)‖ ≤ C*decay k := decay_of_pure m _ (pure r hr) k
  change ‖(rho k^m*‖coeff k (v r)‖)^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (mul_nonneg (pow_nonneg rd _) (norm_nonneg _)) upper 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg dn (sub_nonneg.mpr du)] : decay k^2≤decay k) (sq_nonneg _)

def channelSq (m : ℕ) (A : Fin 2 → Block) (B : Block) :=
  ∑ z : Channel, normSq m (channel A B z)

private theorem pure_channel {m : ℕ} {A : Fin 2 → Block} {B : Block} {f : Comps → Field}
    {P F : ℝ} (h : AtOrder m A B f P F) (z : Channel) : PureBound m (channel A B z) P := by
  obtain ⟨i,j,t⟩ := z
  fin_cases t <;> first | exact h.lower _ _ | exact h.matrices 0 _ _ | exact h.matrices 1 _ _

theorem own_spectrum {m : ℕ} {A : Fin 2 → Block} {B : Block} {f : Comps → Field}
    {P F : ℝ} (h : AtOrder m A B f P F) :
    Spectrum m A B f (channelSq m A B) (sourceSq m f) :=
  ⟨fun z => (measured _ _ (pure_channel h z)).1,fun i => (measured _ _ (h.forcing i)).1,le_rfl,le_rfl⟩

def matrixSup (m : ℕ) (P : ℝ) := 27*((3:ℝ)^(2*m+1)*P^2)

theorem uniform_spectrum {m : ℕ} {A : Fin 2 → Block} {B : Block} {f : Comps → Field}
    {P F : ℝ} (h : AtOrder m A B f P F) :
    Spectrum m A B f (matrixSup m P) (forcingSup m F) := by
  have s := own_spectrum h
  refine ⟨s.coeffSum,s.sourceSum,?_,?_⟩
  · have sum := Finset.sum_le_sum fun z (_ : z∈(Finset.univ : Finset Channel)) => (measured m _ (pure_channel h z)).2
    exact sum.trans_eq (by simp [matrixSup,Channel])
  · have sum := Finset.sum_le_sum fun i (_ : i∈(Finset.univ : Finset Comps)) => (measured m _ (h.forcing i)).2
    exact sum.trans_eq (by simp [forcingSup])

theorem actual_inputs {a b : ℝ} (m : ℕ) (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j i l, ContinuousOn (fun r => A r j i l) (Icc a b))
    (hb : ∀ i l, ContinuousOn (fun r => B r i l) (Icc a b))
    (hf : ∀ i, ContinuousOn (fun r => f r i) (Icc a b))
    (P F : ℕ → ℝ) (data : ∀ n, 0<n → ∀ r∈Icc a b, AtOrder n (A r) (B r) (f r) (P n) (F n)) :
    ContinuousOn (fun r => channelSq m (A r) (B r)) (Icc a b) ∧
    ContinuousOn (fun r => sourceSq m (f r)) (Icc a b) ∧
    (∀ r∈Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧
      (moment 1 (A r) (B r))^2≤coefficientBound 1 (P 4)) ∧
    (∀ r∈Icc a b, Spectrum 3 (A r) (B r) (f r) (matrixSup 3 (P 3)) (forcingSup 3 (F 3))) := by
  refine ⟨continuousOn_finset_sum _ (fun z _ => ?_),continuousOn_finset_sum _ (fun i _ => ?_),?_,?_⟩
  · apply norm_cont m _ _ (fun r hr => pure_channel (data (m+3) (by omega) r hr) z)
    obtain ⟨i,j,t⟩ := z
    fin_cases t <;> first | exact hb i j | exact ha 0 i j | exact ha 1 i j
  · exact norm_cont m _ (hf i) (fun r hr => (data (m+3) (by omega) r hr).forcing i)
  · intro r hr
    have l := coefficient_moment 1 (A r) (B r) (data 4 (by decide) r hr).matrices (data 4 (by decide) r hr).lower
    have n : 0≤moment 1 (A r) (B r) := by unfold moment; apply tsum_nonneg; intro k; unfold weighted envelope scalarSize rho; positivity
    exact ⟨l.1,pow_le_pow_left₀ n l.2 2⟩
  · exact fun r hr => uniform_spectrum (data 3 (by decide) r hr)

/-- The high frequencies of the coefficients and source enter through their exact, time-integrated squared Sobolev norms. -/
theorem solution {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, |σ n k|≤1) (off : ∀ n k, k∉W n → σ n k=0)
    (approx : ∀ k, Tendsto (fun n => (σ n k:ℂ)) atTop (𝓝 1))
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
    (ha : ∀ j p k, ContDiffOn ℝ Order (fun t => first hab.le A t j p k) (Icc a b))
    (hb : ∀ p k, ContDiffOn ℝ Order (fun t => lower hab.le B t p k) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => src hab.le f t p) (Icc a b))
    (S D : ℕ → ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (forms : ∀ n, Forms (a:=a) (b:=b) (W n) (S n) (D n) (σ n) (first hab.le A) (lower hab.le B) c M G H)
    (P F : ℕ → ℝ) (data : ∀ m, 0<m → ∀ r∈Icc a b,
      AtOrder m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) :
    ∃ z : Index → Trace a b,
      let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      (∀ i (t : Time a b), ContDiff ℝ Order (fun p : ℝ×ℝ => V i (t,point p.1 p.2))) ∧
      ∀ d i t, t∈Icc a b → Summable (smass (d+1) (slice hab.le (V i) t)) ∧
        c*normSq (d+1) (slice hab.le (V i) t) ≤
          DifferentiatedGalerkinTimeIntegral.integralBound a b c M G H (coefficientBound 1 (P 4))
            (matrixSup 3 (P 3)) (forcingSup 3 (F 3)) d
            (fun r => channelSq (d+1) (first hab.le A r) (lower hab.le B r))
            (fun r => sourceSq (d+1) (src hab.le f r)) t := by
  obtain ⟨z,iz,tz,sz,cz,est⟩ := DifferentiatedGalerkinTimeIntegral.solution hab W σ hs off approx A B f ha hb hf
    S D hc hm hg hh forms P F data
  refine ⟨z,iz,tz,sz,cz,?_⟩
  intro d i t ht
  obtain ⟨ca,cf,low,mid⟩ := actual_inputs (d+1) _ _ _ (fun j p l => (ha j p l).continuousOn)
    (fun p l => (hb p l).continuousOn) (fun p => (hf p).continuousOn) P F data
  exact est d _ _ _ _ _ ca cf (sq_nonneg _) low mid (fun r hr => own_spectrum (data (d+1) (by omega) r hr)) i t ht

#print axioms solution

#print axioms actual_inputs
end
end Schlafli.DifferentiatedGalerkinActualNorm
