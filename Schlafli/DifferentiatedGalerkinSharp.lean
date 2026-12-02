import Schlafli.DifferentiatedGalerkinData

namespace Schlafli.DifferentiatedGalerkinSharp
open PhysicalGalerkin DifferentiatedGalerkin TorusEvolutionEnergy
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
noncomputable section

private theorem weighted_cs {I : Type*} (s : Finset I) (v a : I → ℝ) (hv : ∀ i, 0≤v i) :
    (∑ k ∈ s, a k*v k)^2 ≤ (∑ k∈s, v k)*∑ k∈s, v k*(a k)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => Real.sqrt (v k)) (fun k => Real.sqrt (v k)*a k)
  simp only [←mul_assoc,Real.mul_self_sqrt (hv _),mul_pow,Real.sq_sqrt (hv _)] at h
  simpa only [mul_comm (v _) (a _)] using h

/-- Reverse Young estimate, summing the input in l¹ and the full coefficient sequence in l².
Every shift is injective and the input/output windows are independent. -/
theorem reversed (W O : Finset Mode) (a v : Mode → ℝ) (hv : ∀ k, 0≤v k) (ha : Summable (fun h => (a h)^2)) :
    ∑ n∈O, (convolution W a v n)^2 ≤ (∑ k∈W, v k)^2 * ∑' h, (a h)^2 := by
  let M := ∑ k∈W, v k
  have mp : 0≤M := Finset.sum_nonneg fun k _ => hv k
  have col (k : Mode) : ∑ n∈O, (a (n-k))^2 ≤ ∑' h, (a h)^2 := by
    have inj : Function.Injective (fun n : Mode => n-k) := fun _ _ e => sub_left_inj.mp e
    rw [←Finset.sum_image (f:=fun h => (a h)^2) (g:=fun n => n-k) inj.injOn]
    exact ha.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ n∈O, M * ∑ k∈W, v k*(a (n-k))^2 := Finset.sum_le_sum fun n _ => weighted_cs W v (fun k => a (n-k)) hv
    _ = M * ∑ k∈W, v k * ∑ n∈O, (a (n-k))^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ M * ∑ k∈W, v k * ∑' h, (a h)^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (col k) (hv k)) mp
    _ = _ := by rw [←Finset.sum_mul,←mul_assoc,←pow_two]

private theorem rho1 (k : Mode) : 1≤rho k := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
private theorem rho3 (k : Mode) : (1/rho k^2)^2 ≤ decay k := by
  have dk : decay k = 1/(1+max |(k 0:ℝ)| |(k 1:ℝ)|)^3 := by
    simp [decay,FourierSchur.latticeWeight,pair,Nat.cast_max,Int.cast_natAbs]
  have h : 1+max |(k 0:ℝ)| |(k 1:ℝ)| ≤ rho k := by
    simp only [rho,Fin.sum_univ_two]; apply add_le_add_left
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have p : 0<1+max |(k 0:ℝ)| |(k 1:ℝ)| := by positivity
  rw [dk,div_pow,one_pow,←pow_mul]
  exact one_div_le_one_div_of_le (pow_pos p _) ((pow_le_pow_left₀ p.le h 3).trans (pow_le_pow_right₀ (rho1 _) (by decide : 3≤2*2)))

private theorem amplitude_nn {W : Finset Mode} (u : State W) (k : Mode) : 0 ≤ amplitude u k := by
  unfold amplitude; split_ifs <;> first | exact Finset.sum_nonneg fun _ _ => norm_nonneg _ | exact le_rfl
private theorem envnn (A : Fin 2 → Block) (B : Block) (h : Mode) : 0 ≤ envelope A B h := by
  unfold envelope scalarSize; positivity
private theorem weight_nn (m : ℕ) (v : Mode → ℝ) (hv : ∀ k, 0 ≤ v k) (k : Mode) :
    0 ≤ weighted m v k := mul_nonneg (pow_nonneg (zero_le_one.trans (rho1 _)) _) (hv _)

theorem amp_bound {W : Finset Mode} (m : ℕ) (u : State W) :
    ∑ k ∈ W, (weighted m (amplitude u) k)^2 ≤ 3*sobMass m u := by
  have cv : (∑ k : W, (weighted m (amplitude u) k)^2) = ∑ k∈W, (weighted m (amplitude u) k)^2 :=
    Finset.sum_attach W (fun k => (weighted m (amplitude u) k)^2)
  rw [←cv,sobMass,mass_sum,Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Comps)
    (fun _ => (1:ℝ)) (fun j => ‖u (j,k)‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.smul_one_eq_cast] at H
  simp only [multiplier,norm_mul,sob,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans (rho1 _)) _),
    weighted,amplitude,dif_pos k.property,mul_pow,←Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left H (sq_nonneg (rho k^m))
  convert z using 1 <;> ring

theorem low_solution {W : Finset Mode} (u : State W) :
    (∑ k∈W, weighted 1 (amplitude u) k)^2 ≤ radius*(3*sobMass 3 u) := by
  have identify (k : Mode) : weighted 1 (amplitude u) k = (1/rho k^2)*weighted 3 (amplitude u) k := by
    unfold weighted; have hp : 0<rho k := lt_of_lt_of_le zero_lt_one (rho1 _); field_simp; ring
  simp_rw [identify]
  have first : ∑ k∈W, (1/rho k^2)^2 ≤ radius := (Finset.sum_le_sum fun k _ => rho3 k).trans
    (decaySummable.sum_le_tsum _ (fun k _ => FourierSchur.latticeWeight_nonneg 3 (pair k)))
  have rad : 0≤radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg 3 (pair k)
  refine (Finset.sum_mul_sq_le_sq_mul_sq W _ _).trans ?_
  exact mul_le_mul first (amp_bound 3 u) (Finset.sum_nonneg fun _ _ => sq_nonneg _) rad

def coefficientEnergy (m : ℕ) (A : Fin 2 → Block) (B : Block) :=
  ∑' h, (weighted m (envelope A B) h)^2

/-- Sobolev-sharp high coefficient order for the actual double-filtered generator on T².
No high coefficient Wiener norm appears. The low solution costs only H³. -/
theorem tame {W : Finset Mode} (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : Fin 2 → Block) (B : Block) (u : State W)
    (lo : Summable (weighted 1 (envelope A B))) (hi : Summable (fun k => (weighted (d+1) (envelope A B) k)^2)) :
    massOf (comm (sob (d+1)) σ A B u) ≤ 18*constant d^2 *
      (radius*coefficientEnergy (d+1) A B*sobMass 3 u+(moment 1 A B)^2*sobMass (d+1) u) := by
  let v := amplitude u
  let a := envelope A B
  let f := convolution W (weighted (d+1) a) (weighted 1 v)
  let g := convolution W (weighted 1 a) (weighted (d+1) v)
  have hf := reversed W W (weighted (d+1) a) (weighted 1 v) (weight_nn _ _ (amplitude_nn u)) hi
  have hg := young W W (weighted 1 a) (weighted (d+1) v) (weight_nn _ _ (envnn A B)) (weight_nn _ _ (amplitude_nn u)) lo
  have fbound : ∑ k∈W, f k^2 ≤ (radius*(3*sobMass 3 u))*coefficientEnergy (d+1) A B :=
    hf.trans (mul_le_mul_of_nonneg_right (low_solution u) (tsum_nonneg fun _ => sq_nonneg _))
  have gbound : ∑ k∈W, g k^2 ≤ (moment 1 A B)^2*(3*sobMass (d+1) u) :=
    hg.trans (mul_le_mul_of_nonneg_left (amp_bound _ _) (sq_nonneg _))
  have pt (i : Comps) (k : W) : ‖comm (sob (d+1)) σ A B u (i,k)‖^2 ≤
      2*(constant d)^2*(f k^2+g k^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (pointwise d σ hs A B u (i,k)) 2
    change _ ≤ (constant d*(f k+g k))^2 at h
    nlinarith only [h,mul_nonneg (sq_nonneg (constant d)) (sq_nonneg (f k-g k))]
  rw [mass_sum,Finset.sum_comm]
  calc
    _ ≤ ∑ i : Comps, ∑ k : W, 2*(constant d)^2*(f k^2+g k^2) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => pt i k
    _ = 6*(constant d)^2*((∑ k∈W, f k^2)+(∑ k∈W, g k^2)) := by
      have cv : (∑ k : W, 2*(constant d)^2*(f k^2+g k^2)) = ∑ k∈W, 2*(constant d)^2*(f k^2+g k^2) :=
        Finset.sum_attach W (fun k => 2*(constant d)^2*(f k^2+g k^2))
      rw [cv,←Finset.mul_sum,Finset.sum_add_distrib]; simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add fbound gbound) (by positivity : 0 ≤ 6*(constant d)^2)).trans_eq (by ring)

#print axioms tame
end
end Schlafli.DifferentiatedGalerkinSharp
