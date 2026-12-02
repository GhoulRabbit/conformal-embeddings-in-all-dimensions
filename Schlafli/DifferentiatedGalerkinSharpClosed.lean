import Schlafli.DifferentiatedGalerkinSharp
namespace Schlafli.DifferentiatedGalerkinSharpClosed
open Set PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData DifferentiatedGalerkinSharp
open FiniteHilbertEnergy
noncomputable section
private theorem positive {W : Finset Mode} (u : State W) : 0≤massOf u := by
  rw [mass_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem closed {a b : ℝ} (W : Finset Mode) (d : ℕ) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    {c M G H low high β L Fmax : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (hlo : 0≤low) (hhi : 0≤high) (hb : 0≤β)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (coefficients : ∀ r ∈ Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧
      Summable (fun k => (weighted (d+1) (envelope (A r) (B r)) k)^2) ∧
      (moment 1 (A r) (B r))^2 ≤ low ∧ radius*coefficientEnergy (d+1) (A r) (B r) ≤ high)
    (u f : ℝ → State W)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+f r) (Icc a b) r)
    (base : ∀ r ∈ Icc a b, sobMass 3 (u r) ≤ β*sobMass (d+1) (u r)+L)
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
  have commBound := DifferentiatedGalerkinSharp.tame d σ hs (A r) (B r) (u r) s₁ s₂
  change massOf _ ≤ scale d *
    (radius*coefficientEnergy (d+1) (A r) (B r)*sobMass 3 (u r) + (moment 1 (A r) (B r))^2*sobMass (d+1) (u r)) at commBound
  have v₁ := mul_le_mul_of_nonneg_right b₁ (positive (multiplier (sob (d+1)) (u r)))
  have v₂ := mul_le_mul_of_nonneg_right b₂ (positive (multiplier (sob 3) (u r)))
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

def baseK (G H M low mid c : ℝ) := (G+H+M+M*(2*scale 2*(low+mid*1)))/c
def baseBound (a b c G H M low mid F₁ : ℝ) :=
  gronwallBound 0 (baseK G H M low mid c) (M*(2*F₁)) (b-a)/c

/-- All positive spatial Sobolev orders for the actual zero-data finite evolution. The same
order-three calculation bootstraps the low norm for every higher estimate. Both constants below
are independent of W and the high coefficient moment occurs only outside the growth exponent. -/
theorem zero_data {a b : ℝ} (W : Finset Mode) (d : ℕ) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    {c M G H low mid high F₁ Fm : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (hlo : 0≤low) (hmid : 0≤mid) (hhi : 0≤high) (h₁ : 0≤F₁) (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (coefficients : ∀ r ∈ Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧
      Summable (fun k => (weighted (d+1) (envelope (A r) (B r)) k)^2) ∧
      (moment 1 (A r) (B r))^2 ≤ low ∧ radius*coefficientEnergy (d+1) (A r) (B r) ≤ high)
    (third : ∀ r ∈ Icc a b, Summable (fun k => (weighted 3 (envelope (A r) (B r)) k)^2) ∧ radius*coefficientEnergy 3 (A r) (B r) ≤ mid)
    (u f : ℝ → State W) (start : u a=0)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+f r) (Icc a b) r)
    (f₁ : ∀ r ∈ Icc a b, sobMass 3 (f r) ≤ F₁)
    (fm : ∀ r ∈ Icc a b, sobMass (d+1) (f r) ≤ Fm) (t : ℝ) (ht : t ∈ Icc a b) :
    c*sobMass (d+1) (u t) ≤ gronwallBound 0 ((G+H+M+M*(2*scale d*low))/c)
      (M*(2*(scale d*high*baseBound a b c G H M low mid F₁+Fm))) (t-a) := by
  let kk := baseK G H M low mid c
  have kpos : 0 ≤ kk := by dsimp [kk,baseK,scale]; positivity
  have lowBound (r) (hr : r∈Icc a b) : sobMass 3 (u r) ≤ baseBound a b c G H M low mid F₁ := by
    have tmp := closed W 2 S D σ hs A B hc hm hg hh hlo hmid (by norm_num : (0:ℝ)≤1)
      forms (fun r hr => ⟨(coefficients r hr).1,(third r hr).1,(coefficients r hr).2.2.1,(third r hr).2⟩)
      u f du (L:=0) (fun _ _ => by simp) f₁ r hr
    rw [start,at_zero,mul_zero] at tmp
    have p : c*sobMass 3 (u r) ≤ gronwallBound 0 kk (M*(2*F₁)) (r-a) := by
      simpa only [mul_zero,zero_add,baseK,kk,Nat.zero_add] using tmp
    have q := (zero_monotone kk _ kpos (by positivity : 0 ≤ M*(2*F₁))) (sub_le_sub_right hr.2 a)
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le (p.trans q))
  have z := closed W d S D σ hs A B hc hm hg hh hlo hhi (by norm_num : (0:ℝ)≤0) forms coefficients u f du
    (L:=baseBound a b c G H M low mid F₁) (fun r hr => by simpa using lowBound r hr) fm t ht
  simpa only [start,at_zero,mul_zero,add_zero] using z

#print axioms closed
#print axioms zero_data
end
end Schlafli.DifferentiatedGalerkinSharpClosed
