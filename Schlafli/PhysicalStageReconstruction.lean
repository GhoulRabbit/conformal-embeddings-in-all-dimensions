import Schlafli.PhysicalStageFrechet
import Schlafli.ActualReconstructionBounds
import Schlafli.ActualReconstructionChart

namespace Schlafli.PhysicalStageReconstruction
open Set ParameterVariation PhysicalGalerkin SpatialJetSmooth SpatialJetCalculus
open RealCauchyRightInverse TorusCauchyRightInverse ActualReconstructionBounds
open ThreeMovingPencil MovingMetricIdentity MovingEvolution DifferentiatedGalerkinMixedGrowth MeasureTheory
open scoped ContDiff
noncomputable section

def solution (U : Comps → Family 0 1) : T → T :=
  realSolution (TorusCauchyRightInverse.shift (readSlab (fun i => U i [])) TorusCauchyRightInverse.center)

private def L : T →L[ℝ] SpaceTime := spacetime.comp MovingSection.coords
private abbrev strip := region 0 1
private theorem strip_open : IsOpen strip := isOpen_Ioo.prod isOpen_univ
private abbrev a₀ := TorusCauchyRightInverse.center
private abbrev A := fun p : SpaceTime => p+a₀
private abbrev pre := A ⁻¹' strip
private theorem shift_reg : ContDiff ℝ ∞ A := contDiff_id.add contDiff_const
private theorem pre_open : IsOpen pre := strip_open.preimage shift_reg.continuous
private theorem inside {R : ℝ} (hr : R≤1/6) {x : T} (hx : x∈Metric.ball 0 R) : L x∈pre :=
  ⟨(centered_ball hr hx).1,mem_univ _⟩

private theorem vector_reg (U : Comps → Family 0 1) (h : ∀ i, smooth zero_le_one ∞ (U i)) :
    ContDiffOn ℝ ∞ (readSlab (fun i => U i [])) strip :=
  contDiffOn_pi.mpr (fun i => h i [])

private theorem pre_reg (U : Comps → Family 0 1) (h : ∀ i, smooth zero_le_one ∞ (U i)) :
    ContDiffOn ℝ ∞ ((readSlab (fun i => U i [])) ∘ A) pre :=
  (vector_reg U h).comp shift_reg.contDiffOn (fun _ hx => hx)

private theorem solution_reg (U : Comps → Family 0 1) (h : ∀ i, smooth zero_le_one ∞ (U i))
    {R : ℝ} (hr : R≤1/6) :
    ContDiffOn ℝ ∞ (solution U ∘ MovingSection.coords) (Metric.ball 0 R) :=
  reVec.contDiff.comp_contDiffOn (((pre_reg U h).comp_continuousLinearMap L).mono (fun _ => inside hr))

private theorem affine_jet (U : Comps → Family 0 1) (h : ∀ i, smooth zero_le_one ∞ (U i))
    (k : ℕ) {x : T} (hx : L x ∈ pre) :
    ‖iteratedFDeriv ℝ k (solution U ∘ MovingSection.coords) x‖ ≤
      ‖reVec‖*‖L‖^k*‖iteratedFDeriv ℝ k (readSlab (fun i => U i [])) (A (L x))‖ := by
  let V := readSlab (fun i => U i [])
  let G := V ∘ A
  have hG : ContDiffOn ℝ ∞ G pre := pre_reg U h
  have hF := hG.comp_continuousLinearMap L
  have op := pre_open.preimage L.continuous
  have nn : (k:WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have gg := hG.contDiffAt (pre_open.mem_nhds hx)
  have ff := hF.contDiffAt (op.mem_nhds hx)
  have ider := L.iteratedFDerivWithin_comp_right hG pre_open.uniqueDiffOn op.uniqueDiffOn hx nn
  rw [iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn (ff.of_le nn) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv pre_open.uniqueDiffOn (gg.of_le nn) hx] at ider
  change ‖iteratedFDeriv ℝ k (reVec ∘ G ∘ L) x‖ ≤ _
  rw [reVec.iteratedFDeriv_comp_left ff nn,ider]
  apply (reVec.norm_compContinuousMultilinearMap_le _).trans
  have b := (iteratedFDeriv ℝ k G (L x)).norm_compContinuousLinearMap_le (fun _ : Fin k => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at b
  have sh : iteratedFDeriv ℝ k G (L x) = iteratedFDeriv ℝ k V (A (L x)) :=
    iteratedFDeriv_comp_add_right _ _ _
  rw [sh] at b ⊢
  calc
    _ ≤ ‖reVec‖*(‖iteratedFDeriv ℝ k V (A (L x))‖*‖L‖^k) :=
      mul_le_mul_of_nonneg_left b (norm_nonneg reVec)
    _ = _ := by dsimp only [V]; ring

private theorem vector_jet (U : Comps → Family 0 1) (h : ∀ i, smooth zero_le_one ∞ (U i))
    (k : ℕ) {p : SpaceTime} (hp : p∈strip) {B : ℝ} (bn : 0≤B)
    (bd : ∀ i, ‖iteratedFDeriv ℝ k (lift zero_le_one (U i [])) p‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (readSlab (fun i => U i [])) p‖ ≤ B := by
  let V := readSlab (fun i => U i [])
  have sm : ContDiffAt ℝ ∞ V p := (vector_reg U h).contDiffAt (strip_open.mem_nhds hp)
  apply ContinuousMultilinearMap.opNorm_le_bound bn
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg bn (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2
  intro i
  let ev : Z →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have e : iteratedFDeriv ℝ k (lift zero_le_one (U i [])) p =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k V p) :=
    ev.iteratedFDeriv_comp_left sm (WithTop.coe_le_coe.mpr le_top)
  have c : (iteratedFDeriv ℝ k V p v) i = iteratedFDeriv ℝ k (lift zero_le_one (U i [])) p v := by
    rw [e]; rfl
  rw [c]
  exact ((iteratedFDeriv ℝ k (lift zero_le_one (U i [])) p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (bd i) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem solution_growth {ι : Type*} (U : ι → Comps → Family 0 1) (T₀ h : ι → ℝ)
    (scale : ∀ n, 1≤T₀ n) (mass : ∀ n, 0≤h n)
    (tower : ∀ n i, Tower (U n i)) (sm : ∀ n i, smooth zero_le_one ∞ (U n i))
    (mixed : ∀ i q s, Bound T₀ h 0 1 (q+s.length)
      (fun n x => DifferentiatedGalerkinMixedEquation.jet zero_le_one x q (U n i s)))
    {R : ℝ} (hr : R≤1/6) (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n x, x∈Metric.ball 0 R →
      ‖iteratedFDeriv ℝ k (solution (U n) ∘ MovingSection.coords) x‖ ≤ C*(T₀ n)^k*h n := by
  choose B nn bd using fun i => PhysicalStageFrechet.bound zero_le_one (fun n => U n i)
    (fun n => tower n i) (fun n => sm n i) T₀ h (mixed i) k
  let C := ∑ i,B i
  have cm : 0≤C := Finset.sum_nonneg (fun i _ => nn i)
  refine ⟨‖reVec‖*‖L‖^k*C,by positivity,fun n x hx => ?_⟩
  have hn := zero_le_one.trans (scale n)
  have z := inside hr hx
  have all := vector_jet (U n) (sm n) k z (mul_nonneg (mul_nonneg cm (pow_nonneg hn _)) (mass n))
    (fun i => (bd i n _ z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)) (pow_nonneg hn _)) (mass n)))
  exact (affine_jet (U n) (sm n) k z).trans ((mul_le_mul_of_nonneg_left all
    (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans_eq (by ring))

#print axioms solution_growth

/-- Uniform over all six uncut corrections, including the conformal row. The
solution contributes at most one derivative during geometric elimination. The
residual amplitude h occurs linearly at every order. The only size assumptions
on the moving metric here concern the actual inverse-column and datum entries. -/
theorem corrections {ι : Type*} (U : ι → Comps → Family 0 1) (T₀ h : ι → ℝ)
    (scale : ∀ n, 1≤T₀ n) (mass : ∀ n, 0≤h n)
    (tower : ∀ n i, Tower (U n i)) (sm : ∀ n i, smooth zero_le_one ∞ (U n i))
    (mixed : ∀ i q s, Bound T₀ h 0 1 (q+s.length)
      (fun n x => DifferentiatedGalerkinMixedEquation.jet zero_le_one x q (U n i s)))
    {R : ℝ} (hr : R≤1/6) (s : ℝ) (u : ι→T→T) (v : ι→T→N) (w : ι→T→ℝ) (e : ι→T→J3)
    (hsu : ∀ n, ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R))
    (hsv : ∀ n, ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R))
    (hsw : ∀ n, ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R))
    (hse : ∀ n i, ContDiffOn ℝ ∞ (fun x => e n x i i) (Metric.ball 0 R))
    (pos : ∀ n x, x∈Metric.ball 0 R → 0<1+s*w n x)
    (good : ∀ n x, x∈Metric.ball 0 R → 2 < (pivot (actualJet s (u n) (v n) x)).det)
    (a : ℕ) (C D : ℕ→ℝ) (cn : ∀ k,0≤C k) (dn : ∀ k,0≤D k)
    (coeff : ∀ k n q r x, x∈Metric.ball 0 R →
      jet k (coefficient s (u n) (v n) (w n) q r) x ≤ C k*(T₀ n)^(k+a))
    (input : ∀ k n i x, x∈Metric.ball 0 R →
      jet k (fun y => PhysicalRightInverse.datum s (w n) (e n) y i i) x ≤ D k*(T₀ n)^(k+1)*h n)
    (k : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x, x∈Metric.ball 0 R →
      jet k (correction s (u n) (v n) (w n) (solution (U n)) (PhysicalRightInverse.datum s (w n) (e n)) q) x
        ≤ B*(T₀ n)^(k+a+1)*h n := by
  let Ω := Metric.ball (0:T) R
  let H := fun n => PhysicalRightInverse.datum s (w n) (e n)
  have op : IsOpen Ω := Metric.isOpen_ball
  have reg n := solution_reg (U n) (sm n) hr
  have hH n i : ContDiffOn ℝ ∞ (fun y => H n y i i) Ω :=
    (hse n i).div (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul (hsw n))))
      (fun x hx => mul_ne_zero (by norm_num) (pos n x hx).ne')
  choose B bn b using solution_growth U T₀ h scale mass tower sm mixed hr
  let V := fun l => B l+B (l+1)+D l
  have vn (l : ℕ) : 0≤V l := add_nonneg (add_nonneg (bn _) (bn _)) (dn _)
  have slotBound (l : ℕ) (n : ι) (r : Six) (x : T) (hx : x∈Ω) :
      jet l (slot (solution (U n)) (H n) r) x ≤ V l*(T₀ n)^(l+1)*h n := by
    have nn := zero_le_one.trans (scale n)
    have hxreg := (reg n).contDiffAt (op.mem_nhds hx)
    cases r with
    | inl i =>
      apply (slot_left _ _ i l x (hxreg.of_le (WithTop.coe_le_coe.mpr le_top))).trans
      apply (b l n x hx).trans
      apply mul_le_mul_of_nonneg_right _ (mass n)
      exact mul_le_mul (by dsimp [V]; linarith [bn (l+1),dn l])
        (pow_le_pow_right₀ (scale n) (Nat.le_succ l)) (pow_nonneg nn _) (vn l)
    | inr i =>
      apply (slot_right _ _ i l x (hxreg.of_le (WithTop.coe_le_coe.mpr le_top))
        (((hH n i).contDiffAt (op.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))).trans
      apply (add_le_add (b (l+1) n x hx) (input l n i x hx)).trans
      have ub : 0≤B l*(T₀ n)^(l+1)*h n := mul_nonneg (mul_nonneg (bn _) (pow_nonneg nn _)) (mass n)
      dsimp [V]; linarith only [ub]
  let coef := fun l => (k.choose l : ℝ)*C l*V (k-l)
  refine ⟨∑ _r : Six, ∑ l ∈ Finset.range (k+1),coef l,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cn _)) (vn _),?_⟩
  intro n q x hx
  have mreg := coefficient_smooth op (hsu n) (hsv n) (hsw n) (good n) q
  have ureg := slot_smooth op (reg n) (hH n)
  apply (correction_leibniz s (u n) (v n) (w n) (solution (U n)) (H n) q k op mreg ureg x hx).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum; intro r _
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum; intro l hl
  have lk := Finset.mem_range.mp hl
  have nn := zero_le_one.trans (scale n)
  have est := mul_le_mul (mul_le_mul_of_nonneg_left (coeff l n q r x hx) (Nat.cast_nonneg (k.choose l)))
    (slotBound (k-l) n r x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (cn _) (pow_nonneg nn _)))
  apply est.trans_eq
  dsimp only [coef]
  rw [show k+a+1 = (l+a)+(k-l+1) by omega,pow_add]
  ring

#print axioms corrections

/-- Three observable contributions to the right inverse before applying the
pivot inverse. This gauge uses only first derivatives of the solution, with
no supremum estimate on it or any derivative of the inverse matrix. -/
def lowData (f : T→T) (H : T→J3) (x : T) :=
  (∑ i, (f (MovingSection.coords x) i)^2) +
  2*(∑ i, (MovingSection.jac (f ∘ MovingSection.coords) x i i)^2) + 2*∑ i, (H x i i)^2

private theorem slots_low (f : T→T) (H : T→J3) (x : T) :
    ∑ r, (slot f H r x)^2 ≤ lowData f H x := by
  rw [Fintype.sum_sum_type]
  change (∑ i,(f (MovingSection.coords x) i)^2) + ∑ i,
    ((MovingSection.jac (f ∘ MovingSection.coords) x i i)-H x i i)^2 ≤ _
  unfold lowData
  rw [add_assoc]
  apply add_le_add_left
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (MovingSection.jac (f ∘ MovingSection.coords) x j j+H x j j)]

private theorem point_low (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (f : T→T) (H : T→J3)
    (q : Six) (x : T) (C : ℝ) (bound : ∀ r, |coefficient s u v w q r x|≤C) :
    (correction s u v w f H q x)^2 ≤ 6*C^2*lowData f H x := by
  let M := fun r => coefficient s u v w q r x
  let X := fun r => slot f H r x
  have co : ∑ r, (M r)^2 ≤ 6*C^2 := by
    calc
      _ ≤ ∑ _r : Six, C^2 := Finset.sum_le_sum fun r _ => by
        simpa only [M,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound r) 2
      _ = _ := by simp [Six,ThreeMovingPencil.I]
  rw [correction_eq]; change (∑ r,M r*X r)^2 ≤ _
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ M X).trans
  exact mul_le_mul co (slots_low f H x) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

/-- Genuine low physical L² estimate, linear in the residual amplitude e.
It needs no high-norm data. The domain may be the whole measurable Newton
ball and the only coefficient measurement is the size of the pivot entries. -/
theorem low_residual (μ : Measure T) {K : Set T} (hk : MeasurableSet K)
    (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (U : Comps → Family 0 1) (raw : T→J3)
    {C P e : ℝ} (pc : 0≤C) (pp : 0≤P) (pe : 0≤e)
    (bound : ∀ q r x, x∈K → |coefficient s u v w q r x|≤C)
    (integr : IntegrableOn (lowData (solution U) (PhysicalRightInverse.datum s w raw)) K μ)
    (residual : (∫ x in K, lowData (solution U) (PhysicalRightInverse.datum s w raw) x ∂μ) ≤ (P*e)^2)
    (q : Six) :
    Real.sqrt (∫ x in K, (correction s u v w (solution U) (PhysicalRightInverse.datum s w raw) q x)^2 ∂μ) ≤
      (Real.sqrt 6*C*P)*e := by
  let H := PhysicalRightInverse.datum s w raw
  have pw := ae_restrict_of_forall_mem (μ:=μ) hk (fun x hx => point_low s u v w (solution U) H q x C (fun r => bound q r x hx))
  have le := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integr.const_mul (6*C^2)) pw
  rw [integral_const_mul] at le
  have sq := le.trans (mul_le_mul_of_nonneg_left residual (by positivity : 0≤6*C^2))
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  apply sq.trans_eq
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  ring

#print axioms low_residual
end
end Schlafli.PhysicalStageReconstruction
