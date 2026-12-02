import Schlafli.DifferentiatedGalerkinClosed
import Mathlib.MeasureTheory.Group.Integral

namespace Schlafli.DifferentiatedGalerkinData
open PhysicalGalerkin DifferentiatedGalerkinTame DifferentiatedGalerkinClosed TorusEvolutionEnergy
open UnitAddTorus MeasureTheory Complex
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddLeftInvariant := inferInstanceAs (AddCircle.haarAddCircle.IsAddLeftInvariant)
private theorem spaceAdd (n : Mode) (x y : Space) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,AddCircle.toCircle_add,
    Circle.coe_mul,Finset.prod_mul_distrib]

def translate (f : Field) (y : Space) : Field :=
  ⟨fun x => f (y+x), f.continuous.comp (continuous_const.add continuous_id)⟩
theorem translated_coeff (f : Field) (y : Space) (n : Mode) :
    coeff n (translate f y) = mFourier n y * coeff n f := by
  simp only [coeff_integral,mFourierCoeff]
  simp only [smul_eq_mul]
  rw [←integral_const_mul,←integral_add_left_eq_self
    (μ:=volume) (fun x : Space => mFourier n y * (mFourier (-n) x * f x)) y]
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-n) x * f (y+x) = _
  rw [spaceAdd]
  have inv : mFourier n y * mFourier (-n) y = 1 := by
    rw [←mFourier_add,add_neg_cancel,mFourier_zero]; rfl
  calc
    _ = (mFourier n y * mFourier (-n) y) * (mFourier (-n) x * f (y+x)) := by rw [inv,one_mul]
    _ = _ := by ring

def shift (j : Fin 2) (t : ℝ) : Space := Pi.single j (t : UnitAddCircle)
private theorem along (n : Mode) (j : Fin 2) (t : ℝ) :
    mFourier n (shift j t) = fourier (n j) (t : UnitAddCircle) := by
  unfold mFourier shift
  simp only [ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk; rw [Pi.single_eq_of_ne hk,fourier_eval_zero]
  · simp

def unitI : ℂ := 2 * Real.pi * Complex.I
/-- The strong derivative of the translation in the supremum norm is the
ordinary directional derivative field. We divide its value by 2πi here. -/
def Partial (j : Fin 2) (f v : Field) : Prop :=
  HasDerivAt (fun t : ℝ => translate f (shift j t)) (unitI • v) 0

/-- Pointwise coordinate derivatives with a continuous derivative field give
the strong, uniform-norm derivative on the compact torus. -/
theorem partial_of_pointwise {j : Fin 2} {f v : Field}
    (h : ∀ (x : Space) (t : ℝ), HasDerivAt (fun r : ℝ => f (shift j r + x))
      (unitI * v (shift j t + x)) t) : Partial j f v := by
  let F := fun r => translate f (shift j r)
  let V := fun r => unitI • translate v (shift j r)
  have hs : Continuous (shift j) :=
    (continuous_single j).comp (AddCircle.continuous_mk' 1)
  have cv : Continuous V := by
    unfold V
    apply Continuous.const_smul
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact v.continuous.comp ((hs.comp continuous_fst).add continuous_snd)
  have iden (t : ℝ) : F t = F 0 + ∫ r in (0:ℝ)..t, V r := by
    ext x
    have hi := (ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).intervalIntegral_comp_comm
      (cv.intervalIntegrable (μ:=volume) 0 t)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r (_ : r ∈ Set.uIcc 0 t) => h x r)
      ((((ContinuousMap.evalCLM ℝ x : Field →L[ℝ] ℂ).continuous.comp cv)).intervalIntegrable 0 t)
    change F t x = F 0 x + (∫ r in (0:ℝ)..t, V r) x
    rw [show (∫ r in (0:ℝ)..t, V r) x = ∫ r in (0:ℝ)..t, (V r) x from hi.symm]
    change f (shift j t + x) = f (shift j 0 + x) + ∫ r in (0:ℝ)..t, unitI * v (shift j r+x)
    rw [hh]; abel
  have ft := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable (μ:=volume) 0 0)
    cv.stronglyMeasurable.stronglyMeasurableAtFilter (cv.continuousAt (x:=0))
  have td : HasDerivAt F (V 0) 0 := by
    rw [show F = fun t => F 0 + ∫ r in (0:ℝ)..t, V r from funext iden]
    exact ft.const_add (F 0)
  have init : V 0 = unitI • v := by ext x; simp [V,translate,shift]
  rw [init] at td
  exact td

#print axioms partial_of_pointwise
theorem partial_coeff {j : Fin 2} {f v : Field} (h : Partial j f v) (n : Mode) :
    coeff n v = (n j:ℂ)*coeff n f := by
  have left := ((coeff n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => coeff n (translate f (shift j t))) (coeff n (unitI • v)) 0 at left
  simp_rw [translated_coeff,along] at left
  have right := (hasDerivAt_fourier (1:ℝ) (n j) 0).mul_const (coeff n f)
  have eq := left.unique right
  rw [_root_.map_smul,smul_eq_mul] at eq
  have nc : unitI ≠ 0 := by unfold unitI; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_left_cancel₀ nc
  convert eq using 1
  simp [unitI, fourier_eval_zero, mul_assoc]

private theorem norm_coeff (f : Field) (n : Mode) : ‖coeff n f‖ ≤ ‖f‖ := by
  rw [coeff_integral,mFourierCoeff]
  have point (x : Space) : ‖mFourier (-n) x • f x‖ ≤ ‖f‖ := by
    rw [norm_smul]
    have z := (mFourier (-n)).norm_coe_le_norm x
    rw [mFourier_norm] at z
    exact (mul_le_mul z (f.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa using (norm_integral_le_of_norm_le_const (μ:= (volume : Measure Space)) (Filter.Eventually.of_forall point))

/-- Data are continuous fields on the physical torus and classical directional derivatives.
The normalization is ∂/(2πi). Only the zeroth and the last sup norms enter the estimate. -/
structure PureBound (p : ℕ) (f : Field) (B : ℝ) : Prop where
  zeroth : ‖f‖≤B
  pure : ∀ j : Fin 2, ∃ v : ℕ → Field, v 0=f ∧ ‖v p‖≤B ∧ ∀ l<p, ∀ (x : Space) (t : ℝ),
    HasDerivAt (fun r : ℝ => v l (shift j r+x)) (unitI * v (l+1) (shift j t+x)) t

private theorem pure_coeff (p : ℕ) (f : Field) {B : ℝ} (hf : PureBound p f B) (j : Fin 2) (n : Mode) :
    |(n j:ℝ)|^p * ‖coeff n f‖ ≤ B := by
  obtain ⟨v,vz,vp,vd⟩ := hf.pure j
  have ind (l : ℕ) (hl : l≤p) : coeff n (v l) = (n j:ℂ)^l * coeff n f := by
    induction l with
    | zero => simp [vz]
    | succ l ih => rw [partial_coeff (partial_of_pointwise (vd l (by omega))) n,ih (by omega),pow_succ']; ring
  have h := (norm_coeff (v p) n).trans vp
  rw [ind p le_rfl,norm_mul,norm_pow,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

def decay (k : Mode) := FourierSchur.latticeWeight 3 (pair k)

theorem decaySummable : Summable decay := by
  apply (FourierSchur.latticeWeight_summable (by decide : 3≤3)).comp_injective
  intro a b h; ext i; fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private def rmax (n : Mode) := max |(n 0:ℝ)| |(n 1:ℝ)|
private theorem radial (n : Mode) : decay n = 1/(1+rmax n)^3 := by
  simp [decay,FourierSchur.latticeWeight,pair,rmax,Nat.cast_max,Int.cast_natAbs]
private theorem ar (n : Mode) : 1+rmax n ≤ rho n := by
  simp only [rmax,rho,Fin.sum_univ_two]; apply add_le_add_left
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem decay_of_pure (m : ℕ) (f : Field) {B : ℝ} (hf : PureBound (m+3) f B) (n : Mode) :
    rho n^m * ‖coeff n f‖ ≤ (3:ℝ)^(m+3)*B * decay n := by
  let p := m+3
  have nr : 0≤rmax n := (abs_nonneg _).trans (le_max_left _ _)
  have rn : 0<rho n := lt_of_lt_of_le (by linarith : (0:ℝ)<1+rmax n) (ar n)
  have fac : rho n ≤ 3*max 1 (rmax n) := by
    unfold rho; rw [Fin.sum_univ_two]
    linarith [le_max_left (1:ℝ) (rmax n),le_max_right (1:ℝ) (rmax n),
      le_max_left |(n 0:ℝ)| |(n 1:ℝ)|,le_max_right |(n 0:ℝ)| |(n 1:ℝ)|,
      show max |(n 0:ℝ)| |(n 1:ℝ)| = rmax n by rfl]
  have bound : (max 1 (rmax n))^p * ‖coeff n f‖ ≤ B := by
    rcases le_total (rmax n) 1 with h|h
    · rw [max_eq_left h,one_pow,one_mul]; exact (norm_coeff f n).trans hf.zeroth
    · rw [max_eq_right h]
      unfold rmax
      rcases le_total |(n 0:ℝ)| |(n 1:ℝ)| with t|t
      · rw [max_eq_right t]; exact pure_coeff p f hf 1 n
      · rw [max_eq_left t]; exact pure_coeff p f hf 0 n
  have lift := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rn.le fac p) (norm_nonneg (coeff n f))).trans
    (le_of_eq (by rw [mul_pow,mul_assoc]))
  have res : rho n^p*‖coeff n f‖ ≤ (3:ℝ)^p*B :=
    lift.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [radial,mul_one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ rho n^m * ‖coeff n f‖ * (rho n)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (ar n) _) (mul_nonneg (pow_nonneg rn.le _) (norm_nonneg _))
    _ = rho n^p*‖coeff n f‖ := by dsimp [p]; rw [pow_add]; ring
    _ ≤ _ := res

def radius := ∑' k, decay k

/-- Physical sup bounds of order m+3 imply the weighted Fourier l¹ hypothesis of
the evolution theorem, including a common constant when the sup bounds are uniform in time. -/
theorem coefficient_moment (m : ℕ) (A : Fin 2 → Block) (B : Block) {P : ℝ}
    (ha : ∀ j i l, PureBound (m+3) (A j i l) P) (hb : ∀ i l, PureBound (m+3) (B i l) P) :
    Summable (weighted m (envelope A B)) ∧
    moment m A B ≤ 9*(1+4*Real.pi)*3^(m+3)*P*radius := by
  let q := (3:ℝ)^(m+3)*P
  let C := 9*(1+4*Real.pi)*q
  have bound (k : Mode) : weighted m (envelope A B) k ≤ C*decay k := by
    have cell (i j : Comps) : rho k^m * scalarSize A B i j k ≤ (1+4*Real.pi)*q*decay k := by
      have o := decay_of_pure m _ (hb i j) k
      have x := decay_of_pure m _ (ha 0 i j) k
      have y := decay_of_pure m _ (ha 1 i j) k
      have xy := mul_le_mul_of_nonneg_left (add_le_add x y) (by positivity : 0 ≤ 2*Real.pi)
      change _ ≤ (1+4*Real.pi)*((3:ℝ)^(m+3)*P)*decay k
      unfold scalarSize; linarith only [xy,o]
    change rho k^m*(∑ i, ∑ j, scalarSize A B i j k) ≤ _
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cell i j).trans_eq ?_
    simp [C]; ring
  have nn (k : Mode) : 0 ≤ weighted m (envelope A B) k := by
    unfold weighted rho envelope scalarSize; positivity
  have H := (decaySummable.mul_left C)
  have sm := H.of_nonneg_of_le nn bound
  refine ⟨sm,(sm.tsum_le_tsum bound H).trans_eq ?_⟩
  rw [tsum_mul_left]; unfold C q radius; ring

#print axioms coefficient_moment

def sourceBound (m : ℕ) (P : ℝ) := 3*((3:ℝ)^(m+3)*P)^2*radius

theorem bounded_force {W : Finset Mode} (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1) (m : ℕ) (f : Comps → Field)
    {P : ℝ} (hf : ∀ i, PureBound (m+3) (f i) P) :
    sobMass m (force (W:=W) σ f) ≤ sourceBound m P := by
  let q := (3:ℝ)^(m+3)*P
  have dn (k : Mode) : 0≤decay k := FourierSchur.latticeWeight_nonneg _ _
  have dl (k : Mode) : decay k≤1 := by
    rw [radial,div_le_one (by unfold rmax; positivity)]
    apply one_le_pow₀; unfold rmax
    linarith [(abs_nonneg _).trans (le_max_left |(k 0:ℝ)| |(k 1:ℝ)|)]
  have per (k : W) (i : Comps) : ‖DifferentiatedGalerkin.multiplier (sob m) (force (W:=W) σ f) (i,k)‖^2 ≤ q^2*decay k := by
    have rr : 0≤rho k := by unfold rho; positivity
    have h : ‖DifferentiatedGalerkin.multiplier (sob m) (force (W:=W) σ f) (i,k)‖ ≤ q*decay k := by
      simp only [DifferentiatedGalerkin.multiplier,force,sob,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg rr _)]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hs _ k.property) (norm_nonneg _)).trans_eq
        (one_mul _)) (pow_nonneg rr _)).trans (decay_of_pure _ _ (hf i) _)
    have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at sq
    exact sq.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (dn k) (sub_nonneg.mpr (dl k))]) (sq_nonneg q))
  unfold sobMass; rw [mass_sum,Finset.sum_comm]
  calc
    _ ≤ ∑ i : Comps, ∑ k : W, q^2*decay k := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => per k i
    _ = 3*q^2*(∑ k ∈ W, decay k) := by
      have cv : (∑ k : W, q^2*decay k) = ∑ k ∈ W, q^2*decay k := Finset.sum_attach W (fun k : Mode => q^2*decay k)
      rw [cv,←Finset.mul_sum]; simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (decaySummable.sum_le_tsum W fun k _ => dn k) (by positivity)

def coefficientBound (m : ℕ) (P : ℝ) := (9*(1+4*Real.pi)*3^(m+3)*P*radius)^2

structure DataAt (m : ℕ) (A : Fin 2 → Block) (B : Block) (f : Comps → Field) (P F : ℝ) : Prop where
  firstOrder : ∀ j i l, PureBound (m+3) (A j i l) P
  orderZero : ∀ i l, PureBound (m+3) (B i l) P
  forcing : ∀ i, PureBound (m+3) (f i) F

private theorem coefficient_square (m : ℕ) (A : Fin 2 → Block) (B : Block) (f : Comps → Field) {P F : ℝ}
    (h : DataAt m A B f P F) :
    Summable (weighted m (envelope A B)) ∧ (moment m A B)^2 ≤ coefficientBound m P := by
  have x := coefficient_moment m A B h.firstOrder h.orderZero
  have nn : 0≤moment m A B := by
    unfold moment; apply tsum_nonneg; intro k; unfold weighted envelope scalarSize rho; positivity
  exact ⟨x.1,pow_le_pow_left₀ nn x.2 _⟩

/-- Each window has one smooth physical Fourier trajectory for every order. Its initial state is
zero. The only analytic constants from the variable coefficients/forcing in the conclusion
come from classical spatial derivatives of orders 4 and m+3, uniform over the strip. -/
theorem physical_uniform {a b : ℝ} (hab : a<b) (W : Finset Mode) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field)
    (ha : ∀ j p k, ContDiffOn ℝ Order (fun t => A t j p k) (Set.Icc a b))
    (hb : ∀ p k, ContDiffOn ℝ Order (fun t => B t p k) (Set.Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => f t p) (Set.Icc a b))
    (S D : ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H) (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H) :
    ∃ u : ℝ → State W, u a=0 ∧ ContDiffOn ℝ Order u (Set.Icc a b) ∧
      (∀ r∈Set.Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+force σ (f r)) (Set.Icc a b) r) ∧
      ∀ (d : ℕ) (P₁ Pm F₁ Fm : ℝ),
      (∀ r∈Set.Icc a b, DataAt 1 (A r) (B r) (f r) P₁ F₁ ∧ DataAt (d+1) (A r) (B r) (f r) Pm Fm) →
      ∀ t∈Set.Icc a b, let low := coefficientBound 1 P₁
        let high := coefficientBound (d+1) Pm
        let base := baseBound a b c G H M low (sourceBound 1 F₁)
        c*sobMass (d+1) (u t) ≤ gronwallBound 0 ((G+H+M+M*(2*scale d*low))/c)
          (M*(2*(scale d*high*base+sourceBound (d+1) Fm))) (t-a) := by
  obtain ⟨u,ini,sm,du⟩ := amplitudes hab W σ A B f ha hb hf 0
  have eqn (r) (hr : r∈Set.Icc a b) : HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+force σ (f r)) (Set.Icc a b) r := by
    simpa [velocity,force,map_add,mul_add,Pi.add_def] using du r hr
  refine ⟨u,ini,sm,eqn,?_⟩
  intro d P₁ Pm F₁ Fm h t ht
  have nr : 0 ≤ radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  have fn : 0≤sourceBound 1 F₁ := by unfold sourceBound; positivity
  apply zero_data W d S D σ hs A B hc hm hg hh (sq_nonneg _) (sq_nonneg _) fn forms _ u _ ini eqn _ _ t ht
  · intro r hr
    have l := coefficient_square _ _ _ _ (h r hr).1
    have m := coefficient_square _ _ _ _ (h r hr).2
    exact ⟨l.1,m.1,l.2,m.2⟩
  · exact fun r hr => bounded_force σ hs 1 (f r) (h r hr).1.forcing
  · exact fun r hr => bounded_force σ hs (d+1) (f r) (h r hr).2.forcing

#print axioms physical_uniform

#print axioms partial_coeff
end
end Schlafli.DifferentiatedGalerkinData
