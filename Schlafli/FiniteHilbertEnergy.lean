import Schlafli.GalerkinCoercivity
import Schlafli.WaveEnergyODE

namespace Schlafli.FiniteHilbertEnergy
open GalerkinCoercivity CutoffCommutator Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Kernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := Freq → Freq → E →L[ℂ] E
def applyK (W : Finset Freq) (S : Kernel E) (u : Freq → E) (m : Freq) := ∑ k ∈ W, S m k (u k)

def spatialRate (W : Finset Freq) (S : Kernel E) (u du : Freq → E) : ℝ :=
  quadratic W u (applyK W S du) + quadratic W du (applyK W S u)

/-- Exact compatibility with the symmetrized symbol already used for coercivity. -/
def symKernel [CompleteSpace E] (base : Freq → E →L[ℂ] E) (Δ : Freq → Freq → E →L[ℂ] E)
    (m k : Freq) : E →L[ℂ] E := (if k=m then base m else 0) + symCell Δ m k

theorem geometric_energy [CompleteSpace E] (W : Finset Freq) (base : Freq → E →L[ℂ] E)
    (Δ : Freq → Freq → E →L[ℂ] E) (u : Freq → E) :
    quadratic W u (applyK W (symKernel base Δ) u) = quadratic W u (action W base Δ u) := by
  unfold quadratic
  apply Finset.sum_congr rfl
  intro m hm
  have same : applyK W (symKernel base Δ) u m = action W base Δ u m := by
    simp only [applyK,symKernel,ContinuousLinearMap.add_apply,Finset.sum_add_distrib,action]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · simp [hm]
  rw [same]

theorem cross (W : Finset Freq) (S : Kernel E) (u f : Freq → E) {M : ℝ} (hm : 0 ≤ M)
    (bound : mass W (applyK W S u) ≤ M^2*mass W u) :
    2*quadratic W f (applyK W S u) ≤ M*(mass W f + mass W u) := by
  let v := applyK W S u
  let T := ∑ k ∈ W, ‖f k‖*‖v k‖
  have hn (g : Freq → E) : 0 ≤ mass W g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q : quadratic W f v ≤ T := Finset.sum_le_sum fun k _ =>
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
  have cs : T^2 ≤ mass W f * mass W v := Finset.sum_mul_sq_le_sq_mul_sq W _ _
  have hb := cs.trans (mul_le_mul_of_nonneg_left bound (hn f))
  apply (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_of_sq_le_sq _ (mul_nonneg hm (add_nonneg (hn f) (hn u)))
  nlinarith only [hb, sq_nonneg (M*(mass W f-mass W u))]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem balance (W : Finset Freq) {I : Set ℝ} {t : ℝ} {S : ℝ → Kernel E} {D : Kernel E}
    {u : ℝ → Freq → E} {du : Freq → E}
    (hs : ∀ m ∈ W, ∀ k ∈ W, HasDerivWithinAt (fun t => (S t m k).restrictScalars ℝ)
      ((D m k).restrictScalars ℝ) I t)
    (hu : ∀ k ∈ W, HasDerivWithinAt (fun r => u r k) (du k) I t) :
    HasDerivWithinAt (fun r => quadratic W (u r) (applyK W (S r) (u r)))
      (quadratic W (u t) (applyK W D (u t)) + spatialRate W (S t) (u t) du) I t := by
  have dh (m : Freq) (hm : m ∈ W) : HasDerivWithinAt (fun r => applyK W (S r) (u r) m)
      (applyK W D (u t) m+applyK W (S t) du m) I t := by
    simpa only [applyK,Finset.sum_add_distrib,ContinuousLinearMap.coe_restrictScalars'] using
      HasDerivWithinAt.sum (u:=W) (fun k hk => (hs m hm k hk).clm_apply (hu k hk))
  have dq (m : Freq) (hm : m ∈ W) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hu m hm).inner ℂ (dh m hm))
  have eq := HasDerivWithinAt.sum (u:=W) dq
  simpa only [quadratic,spatialRate,Complex.reCLM_apply,inner_add_right,Complex.add_re,
    Finset.sum_add_distrib,Function.comp_def,add_assoc] using eq

private theorem source_split (W : Finset Freq) (S : Kernel E) (u v f : Freq → E) :
    spatialRate W S u (v+f) = spatialRate W S u v +
      (quadratic W u (applyK W S f) + quadratic W f (applyK W S u)) := by
  simp only [spatialRate,quadratic,applyK,Pi.add_apply,map_add,Finset.sum_add_distrib,
    inner_add_right,inner_add_left,Complex.add_re]
  ring

/-- Uniform L² bound for a finite window. The large unbounded first-order
generator enters only through its symmetrized form, on the actual velocity
of the finite matrix ODE. Every input bound is measured in sum of squares. -/
theorem uniform (W : Finset Freq) {a b : ℝ} (S D : ℝ → Kernel E) (u v f : ℝ → Freq → E)
    {c M B H : ℝ} (hc : 0 < c) (hm : 0 ≤ M) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (coerce : ∀ r ∈ Icc a b, c*mass W (u r) ≤ quadratic W (u r) (applyK W (S r) (u r)))
    (bounded : ∀ r ∈ Icc a b, ∀ z, mass W (applyK W (S r) z) ≤ M^2*mass W z)
    (dt : ∀ r ∈ Icc a b, quadratic W (u r) (applyK W (D r) (u r)) ≤ B*mass W (u r))
    (prod : ∀ r ∈ Icc a b, spatialRate W (S r) (u r) (v r) ≤ H*mass W (u r))
    (hs : ∀ r ∈ Icc a b, ∀ m ∈ W, ∀ k ∈ W, HasDerivWithinAt (fun t => (S t m k).restrictScalars ℝ)
      ((D r m k).restrictScalars ℝ) (Icc a b) r)
    (hu : ∀ r ∈ Icc a b, ∀ k ∈ W, HasDerivWithinAt (fun t => u t k) ((v r+f r) k) (Icc a b) r)
    (cf : ContinuousOn (fun r => mass W (f r)) (Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) :
    let K := (H+B+M)/c
    c*mass W (u t) ≤ Real.exp (K*(t-a)) * quadratic W (u a) (applyK W (S a) (u a)) +
      ∫ r in a..t, Real.exp (K*(t-r))*(M*mass W (f r)) := by
  let K := (H+B+M)/c
  let w (r : ℝ) := Real.exp (K*(t-r))
  let e (r : ℝ) := quadratic W (u r) (applyK W (S r) (u r))
  let d (r : ℝ) := quadratic W (u r) (applyK W (D r) (u r)) + spatialRate W (S r) (u r) (v r+f r)
  have he (r) (hr : r ∈ Icc a b) : HasDerivWithinAt e (d r) (Icc a b) r := balance W (hs r hr) (hu r hr)
  have dw (r : ℝ) : HasDerivAt w (-K*w r) r := by
    simpa [w,mul_comm,mul_assoc] using (((hasDerivAt_id r).const_sub t).const_mul K).exp
  have dwE (r : ℝ) (hr : r ∈ Icc a b) := (dw r).hasDerivWithinAt.mul (he r hr)
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have bound (r) (hr : r ∈ Icc a b) : d r ≤ K*e r+M*mass W (f r) := by
    have x := cross W (S r) (u r) (f r) hm (bounded r hr _)
    have y := cross W (S r) (f r) (u r) hm (bounded r hr _)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have cg := mul_le_mul_of_nonneg_left (coerce r hr) hK
    have kc : K*c=H+B+M := by dsimp [K]; field_simp
    rw [← mul_assoc,kc] at cg
    dsimp only [d]; rw [source_split]
    change _ ≤ K * quadratic W (u r) (applyK W (S r) (u r)) + _
    linarith only [x,y,cg,dt r hr,prod r hr]
  have hw : ContinuousOn w (Icc a t) := fun r _ => (dw r).continuousAt.continuousWithinAt
  have hwf : ContinuousOn (fun r => w r*(M*mass W (f r))) (Icc a t) :=
    hw.mul (continuousOn_const.mul (cf.mono sub))
  have result := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    (g:=fun r => w r*e r) (g':=fun r => -K*w r*e r+w r*d r) ht.1
    (fun r hr => (dwE r (sub hr)).continuousWithinAt.mono sub)
    (fun r hr => (dwE r (sub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hr.1,hr.2.trans_le ht.2⟩))
    (hwf.integrableOn_compact isCompact_Icc) (fun r hr => by
      have h := mul_le_mul_of_nonneg_left (bound r (sub (Ico_subset_Icc_self hr))) (Real.exp_pos (K*(t-r))).le
      change w r*d r ≤ w r*(K*e r+M*mass W (f r)) at h
      change -K*w r*e r+w r*d r ≤ w r*(M*mass W (f r))
      nlinarith only [h])
  change c*mass W (u t) ≤ w a*e a+_
  have wt : w t=1 := by simp [w]
  change w t*e t-w a*e a ≤ _ at result
  rw [wt,one_mul] at result
  exact (coerce t ht).trans (by linarith only [result] : e t ≤ _)

#print axioms uniform
end
end Schlafli.FiniteHilbertEnergy
