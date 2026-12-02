import Schlafli.DifferentiatedGalerkinTame
import Mathlib.Analysis.ODE.Gronwall

namespace Schlafli.DifferentiatedGalerkinClosed
open Set MeasureTheory PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin
open DifferentiatedGalerkinTame FiniteHilbertEnergy GalerkinCoercivity
open scoped InnerProductSpace
noncomputable section

/-- The same four coefficient form bounds used at order zero, for all trial states. -/
structure Forms {a b : ℝ} (W : Finset Mode) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (c M G H : ℝ) : Prop where
  coercive : ∀ r ∈ Icc a b, ∀ z : State W, c*massOf z ≤
    quadratic (positions W) (blocks z) (applyK (positions W) (S r) (blocks z))
  bounded : ∀ r ∈ Icc a b, ∀ z, mass (positions W) (applyK (positions W) (S r) z) ≤ M^2*mass (positions W) z
  time : ∀ r ∈ Icc a b, ∀ z : State W, quadratic (positions W) (blocks z)
    (applyK (positions W) (D r) (blocks z)) ≤ G*massOf z
  principal : ∀ r ∈ Icc a b, ∀ z : State W, spatialRate (positions W) (S r) (blocks z)
    (blocks (velocity σ (A r) (B r) z)) ≤ H*massOf z
  derivative : ∀ r ∈ Icc a b, ∀ m ∈ positions W, ∀ k ∈ positions W,
    HasDerivWithinAt (fun t => (S t m k).restrictScalars ℝ) ((D r m k).restrictScalars ℝ) (Icc a b) r

private theorem rate_split (W : Finset Mode) (S : Kernel Hilbert) (v p q : CutoffCommutator.Freq → Hilbert) :
    spatialRate (positions W) S v (p+q) = spatialRate (positions W) S v p +
      (quadratic (positions W) v (applyK (positions W) S q) +
       quadratic (positions W) q (applyK (positions W) S v)) := by
  simp only [spatialRate,quadratic,applyK,Pi.add_apply,map_add,Finset.sum_add_distrib,
    inner_add_right,inner_add_left,Complex.add_re]
  ring

theorem adaptive {a b : ℝ} (W : Finset Mode) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    {c M G H P Q : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H) (hp : 0≤P)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (u f : ℝ → State W)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+f r) (Icc a b) r)
    (source : ∀ r ∈ Icc a b, massOf (f r) ≤ P*massOf (u r)+Q) (t : ℝ) (ht : t ∈ Icc a b) :
    c*massOf (u t) ≤ gronwallBound (M*massOf (u a)) ((G+H+M+M*P)/c) (M*Q) (t-a) := by
  let v := fun r => blocks (u r)
  let z := fun r => blocks (velocity σ (A r) (B r) (u r))
  let F := fun r => blocks (f r)
  let E := fun r => quadratic (positions W) (v r) (applyK (positions W) (S r) (v r))
  let ed := fun r => quadratic (positions W) (v r) (applyK (positions W) (D r) (v r)) +
    spatialRate (positions W) (S r) (v r) (z r+F r)
  let K := (G+H+M+M*P)/c
  have hn : 0≤K := by dsimp [K]; positivity
  have dep (r) (hr : r ∈ Icc a b) : HasDerivWithinAt E (ed r) (Icc a b) r :=
    balance (positions W) (forms.derivative r hr) (blocks_deriv u _ _ (du r hr))
  have rate (r) (hr : r∈Icc a b) : ed r ≤ K * E r + M*Q := by
    have p₁ := cross (positions W) (S r) (v r) (F r) hm (forms.bounded r hr _)
    have p₂ := cross (positions W) (S r) (F r) (v r) hm (forms.bounded r hr _)
    have src := mul_le_mul_of_nonneg_left (source r hr) hm
    have cr := mul_le_mul_of_nonneg_left (forms.coercive r hr (u r)) hn
    have KC : K*c=G+H+M+M*P := by dsimp [K]; field_simp
    rw [←mul_assoc,KC] at cr
    dsimp only [ed]; rw [rate_split]
    change _ ≤ K * quadratic (positions W) (v r) (applyK (positions W) (S r) (v r)) + M*Q
    change M*mass (positions W) (F r) ≤ M*(P*mass (positions W) (v r)+Q) at src
    change (G+H+M+M*P)*mass (positions W) (v r) ≤ K*E r at cr
    have d0 := forms.time r hr (u r)
    have h0 := forms.principal r hr (u r)
    change quadratic (positions W) (v r) (applyK (positions W) (D r) (v r)) ≤ G*mass (positions W) (v r) at d0
    change spatialRate (positions W) (S r) (v r) (z r) ≤ H*mass (positions W) (v r) at h0
    dsimp only [E] at cr
    linarith only [p₁,p₂,d0,h0,src,cr]
  refine (forms.coercive t ht _).trans ?_
  apply le_gronwallBound_of_liminf_deriv_right_le (f:=E) (f':=ed)
    (fun r hr => (dep r hr).continuousWithinAt) _ _ (fun r hr => rate r (Ico_subset_Icc_self hr)) t ht
  · intro r hr z hz
    exact ((dep r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)).liminf_right_slope_le hz
  · exact PhysicalProjectionMass.initial_upper _ _ _ hm (forms.bounded a ⟨le_rfl,ht.1.trans ht.2⟩ _)

theorem mass_add {W : Finset Mode} (u v : State W) : massOf (u+v) ≤ 2*(massOf u+massOf v) := by
  simp only [mass_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  apply Finset.sum_le_sum; intro i _
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u (i,k)) (v (i,k))) 2
  change ‖u (i,k)+v (i,k)‖^2 ≤ _
  nlinarith only [h,sq_nonneg (‖u (i,k)‖-‖v (i,k)‖)]

def moment (m : ℕ) (A : Fin 2 → Block) (B : Block) := ∑' h, weighted m (envelope A B) h
def sobMass {W : Finset Mode} (m : ℕ) (u : State W) := massOf (multiplier (sob m) u)
def scale (d : ℕ) := 18*(constant d)^2

private theorem positive {W : Finset Mode} (u : State W) : 0 ≤ massOf u := by
  rw [mass_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For the first-order baseline choose beta=1, L=0. For higher orders choose beta=0
and L equal to the previously bounded H¹ energy. The high coefficient moment then enters
only the forcing and the exponential growth depends only on the low coefficient moment. -/
theorem closed {a b : ℝ} (W : Finset Mode) (d : ℕ) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    {c M G H low high β L Fmax : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (hlo : 0≤low) (hhi : 0≤high) (hb : 0≤β)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (coefficients : ∀ r ∈ Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧
      Summable (weighted (d+1) (envelope (A r) (B r))) ∧
      (moment 1 (A r) (B r))^2 ≤ low ∧ (moment (d+1) (A r) (B r))^2 ≤ high)
    (u f : ℝ → State W)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+f r) (Icc a b) r)
    (base : ∀ r ∈ Icc a b, sobMass 1 (u r) ≤ β*sobMass (d+1) (u r)+L)
    (forceBound : ∀ r ∈ Icc a b, sobMass (d+1) (f r) ≤ Fmax) (t : ℝ) (ht : t ∈ Icc a b) :
    c*sobMass (d+1) (u t) ≤ gronwallBound (M*sobMass (d+1) (u a))
      ((G+H+M+M*(2*scale d*(low+high*β)))/c) (M*(2*(scale d*high*L+Fmax))) (t-a) := by
  have sc : 0≤scale d := by unfold scale; positivity
  apply adaptive W S D σ A B hc hm hg hh (by positivity) forms
    (fun r => multiplier (sob (d+1)) (u r))
    (fun r => comm (sob (d+1)) σ (A r) (B r) (u r)+multiplier (sob (d+1)) (f r))
    (fun r hr => differentiated _ _ _ _ (du r hr)) _ t ht
  intro r hr
  obtain ⟨s₁,s₂,b₁,b₂⟩ := coefficients r hr
  have commBound := tame d σ hs (A r) (B r) (u r) s₁ s₂
  change massOf _ ≤ scale d *
    ((moment (d+1) (A r) (B r))^2*sobMass 1 (u r) + (moment 1 (A r) (B r))^2*sobMass (d+1) (u r)) at commBound
  have v₁ := mul_le_mul_of_nonneg_right b₁ (positive (multiplier (sob (d+1)) (u r)))
  have v₂ := mul_le_mul_of_nonneg_right b₂ (positive (multiplier (sob 1) (u r)))
  have v₃ := mul_le_mul_of_nonneg_left (base r hr) hhi
  have v₄ := commBound.trans (mul_le_mul_of_nonneg_left (add_le_add (v₂.trans v₃) v₁) sc)
  refine (mass_add _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add v₄ (forceBound r hr)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  change _ = 2*scale d*(low+high*β)*sobMass (d+1) (u r)+2*(scale d*high*L+Fmax)
  unfold sobMass; ring

private theorem zero_monotone (k ε : ℝ) (hk : 0≤k) (hε : 0≤ε) : Monotone (gronwallBound 0 k ε) := by
  intro x y hxy
  by_cases h : k=0
  · simpa [h,gronwallBound] using mul_le_mul_of_nonneg_left hxy hε
  · simp only [gronwallBound,h,if_false,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hk)) _) (div_nonneg hε hk)

private theorem at_zero {W : Finset Mode} (m : ℕ) : sobMass m (0 : State W) = 0 := by
  simp [sobMass,mass_sum,multiplier]

def baseK (G H M low c : ℝ) := (G+H+M+M*(2*scale 0*(low+low*1)))/c
def baseBound (a b c G H M low F₁ : ℝ) :=
  gronwallBound 0 (baseK G H M low c) (M*(2*F₁)) (b-a)/c

/-- All positive spatial Sobolev orders for the actual zero-data finite evolution. The same
order-one calculation bootstraps the low norm for every higher estimate. Both constants below
are independent of W and the high coefficient moment occurs only outside the growth exponent. -/
theorem zero_data {a b : ℝ} (W : Finset Mode) (d : ℕ) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    {c M G H low high F₁ Fm : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (hlo : 0≤low) (hhi : 0≤high) (h₁ : 0≤F₁) (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (coefficients : ∀ r ∈ Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧
      Summable (weighted (d+1) (envelope (A r) (B r))) ∧
      (moment 1 (A r) (B r))^2 ≤ low ∧ (moment (d+1) (A r) (B r))^2 ≤ high)
    (u f : ℝ → State W) (start : u a=0)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+f r) (Icc a b) r)
    (f₁ : ∀ r ∈ Icc a b, sobMass 1 (f r) ≤ F₁)
    (fm : ∀ r ∈ Icc a b, sobMass (d+1) (f r) ≤ Fm) (t : ℝ) (ht : t ∈ Icc a b) :
    c*sobMass (d+1) (u t) ≤ gronwallBound 0 ((G+H+M+M*(2*scale d*low))/c)
      (M*(2*(scale d*high*baseBound a b c G H M low F₁+Fm))) (t-a) := by
  let kk := baseK G H M low c
  have kpos : 0 ≤ kk := by dsimp [kk,baseK,scale]; positivity
  have lowBound (r) (hr : r∈Icc a b) : sobMass 1 (u r) ≤ baseBound a b c G H M low F₁ := by
    have tmp := closed W 0 S D σ hs A B hc hm hg hh hlo hlo (by norm_num : (0:ℝ)≤1)
      forms (fun r hr => ⟨(coefficients r hr).1,(coefficients r hr).1,(coefficients r hr).2.2.1,(coefficients r hr).2.2.1⟩)
      u f du (L:=0) (fun _ _ => by simp) f₁ r hr
    rw [start,at_zero,mul_zero] at tmp
    have p : c*sobMass 1 (u r) ≤ gronwallBound 0 kk (M*(2*F₁)) (r-a) := by
      simpa only [mul_zero,zero_add,baseK,kk,Nat.zero_add] using tmp
    have q := (zero_monotone kk _ kpos (by positivity : 0 ≤ M*(2*F₁))) (sub_le_sub_right hr.2 a)
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (p.trans q))
  have z := closed W d S D σ hs A B hc hm hg hh hlo hhi (by norm_num : (0:ℝ)≤0) forms coefficients u f du
    (L:=baseBound a b c G H M low F₁) (fun r hr => by simpa using lowBound r hr) fm t ht
  simpa only [start,at_zero,mul_zero,add_zero] using z

#print axioms zero_data
#print axioms adaptive
#print axioms closed
end
end Schlafli.DifferentiatedGalerkinClosed
