import Schlafli.DifferentiatedGalerkin

namespace Schlafli.DifferentiatedGalerkinTame
open PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin
open GalerkinCoercivity FourierSchur
noncomputable section

def rho (k : Mode) : ℝ := 1+∑ j, |(k j:ℝ)|
private theorem one_rho (k : Mode) : 1 ≤ rho k := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
private theorem nr (k : Mode) : 0 ≤ rho k := zero_le_one.trans (one_rho k)
private theorem coord (k : Mode) (j : Fin 2) : |(k j:ℝ)| ≤ rho k := by
  unfold rho; linarith [Finset.single_le_sum (fun (i : Fin 2) _ => abs_nonneg (k i:ℝ)) (Finset.mem_univ j)]
private theorem subadd (h k : Mode) : rho (h+k) ≤ rho h+rho k := by
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) => abs_add_le (h i:ℝ) (k i:ℝ))
  simp only [Finset.sum_add_distrib] at H
  unfold rho; simp only [Pi.add_apply,Int.cast_add]; linarith

def constant (d : ℕ) : ℝ := (d+1:ℕ)*2^d
private theorem cnonneg (d : ℕ) : 0 ≤ constant d := by unfold constant; positivity

theorem symbol_difference (d : ℕ) (n k : Mode) :
    |rho n^(d+1)-rho k^(d+1)| * rho k ≤ constant d *
      (rho (n-k)^(d+1)*rho k+rho (n-k)*rho k^(d+1)) := by
  have hn := subadd (n-k) k
  rw [sub_add_cancel] at hn
  have hk := subadd (k-n) n
  have rev : rho (k-n) = rho (n-k) := by
    unfold rho; congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [Pi.sub_apply,Int.cast_sub]; exact abs_sub_comm _ _
  rw [sub_add_cancel,rev] at hk
  have lip : |rho n-rho k| ≤ rho (n-k) := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := abs_pow_sub_pow_le (rho n) (rho k) (d+1)
  simp only [abs_of_nonneg (nr _),Nat.add_sub_cancel] at hp
  have hmax : max (rho n) (rho k) ≤ 2*max (rho (n-k)) (rho k) := by
    apply max_le <;> linarith [le_max_left (rho (n-k)) (rho k),le_max_right (rho (n-k)) (rho k),nr (n-k)]
  have hadd : max (rho (n-k)) (rho k)^d ≤ rho (n-k)^d+rho k^d := by
    rcases le_total (rho (n-k)) (rho k) with H|H
    · rw [max_eq_right H]; linarith [pow_nonneg (nr (n-k)) d]
    · rw [max_eq_left H]; linarith [pow_nonneg (nr k) d]
  have hh : |rho n^(d+1)-rho k^(d+1)| ≤ rho (n-k)*(d+1:ℕ)*((2:ℝ)^d*(rho (n-k)^d+rho k^d)) := by
    refine hp.trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_right lip (by positivity)) _ (pow_nonneg ((nr n).trans (le_max_left _ _)) _) (mul_nonneg (nr _) (by positivity))
    calc
      _ ≤ (2*max (rho (n-k)) (rho k))^d := pow_le_pow_left₀ ((nr n).trans (le_max_left _ _)) hmax _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hadd (by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (nr k)
    _ = _ := by simp only [constant,pow_succ]; ring

def sob (m : ℕ) (k : Mode) : ℂ := (rho k^m:ℝ)

def scalarSize (A : Fin 2 → Block) (B : Block) (i j : Comps) (h : Mode) :=
  ‖coeff h (B i j)‖+(2*Real.pi)*(‖coeff h (A 0 i j)‖+‖coeff h (A 1 i j)‖)
def envelope (A : Fin 2 → Block) (B : Block) (h : Mode) := ∑ i, ∑ j, scalarSize A B i j h
private theorem size_nn (A : Fin 2 → Block) (B : Block) (i j : Comps) (h : Mode) :
    0 ≤ scalarSize A B i j h := by unfold scalarSize; positivity
private theorem env_nn (A : Fin 2 → Block) (B : Block) (h : Mode) : 0 ≤ envelope A B h :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => size_nn _ _ _ _ _
private theorem le_env (A : Fin 2 → Block) (B : Block) (i j : Comps) (h : Mode) :
    scalarSize A B i j h ≤ envelope A B h :=
  (Finset.single_le_sum (fun j _ => size_nn A B i j h) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => size_nn A B i j h)) (Finset.mem_univ i))

theorem entry_bound (A : Fin 2 → Block) (B : Block) (i j : Comps) (n k : Mode) :
    ‖entry A B i j n k‖ ≤ envelope A B (n-k)*rho k := by
  have mp (l : Fin 2) : ‖mult k l‖ ≤ 2*Real.pi*rho k := by
    simp only [mult,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [show ‖(2:ℂ)‖=2 by exact_mod_cast Complex.norm_real (2:ℝ)] <;> try norm_num
    exact mul_le_mul_of_nonneg_left (coord k l) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_env A B i j (n-k)) (nr k))
  unfold entry
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul]
  refine (add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_rho k)) (add_le_add
    (mul_le_mul_of_nonneg_right (mp 0) (norm_nonneg _)) (mul_le_mul_of_nonneg_right (mp 1) (norm_nonneg _)))).trans_eq ?_
  unfold scalarSize; ring

def weighted (m : ℕ) (v : Mode → ℝ) (h : Mode) := rho h^m*v h
def convolution (s : Finset Mode) (a v : Mode → ℝ) (n : Mode) := ∑ k ∈ s, a (n-k)*v k

theorem young (s o : Finset Mode) (a v : Mode → ℝ) (an : ∀ k, 0 ≤ a k)
    (vn : ∀ k, 0 ≤ v k) (asum : Summable a) :
    ∑ n ∈ o, (convolution s a v n)^2 ≤ (∑' h, a h)^2 * ∑ k ∈ s, (v k)^2 := by
  let K (n k : Mode) : ℝ →L[ℝ] ℝ := (a (n-k)) • ContinuousLinearMap.id ℝ ℝ
  have hk (n k : Mode) : ‖K n k‖ ≤ a (n-k) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (an _)
    intro x; change ‖a (n-k)*x‖ ≤ _; simp [norm_mul,Real.norm_eq_abs,abs_of_nonneg (an _)]
  have H := truncated_l2 s o a an asum K (fun n _ k _ => hk n k) v
  have yy (n : Mode) : 0 ≤ convolution s a v n := Finset.sum_nonneg fun k _ => mul_nonneg (an _) (vn _)
  change (∑ n ∈ o, ‖convolution s a v n‖^2) ≤ _ at H
  simpa only [Real.norm_eq_abs,abs_of_nonneg (yy _),abs_of_nonneg (vn _)] using H

def amplitude {W : Finset Mode} (u : State W) (k : Mode) :=
  if hv : k ∈ W then ∑ j, ‖u (j,⟨k,hv⟩)‖ else 0
private theorem amp_nn {W : Finset Mode} (u : State W) (k : Mode) : 0 ≤ amplitude u k := by
  unfold amplitude; split_ifs <;> first | exact Finset.sum_nonneg fun _ _ => norm_nonneg _ | exact le_rfl

private theorem wnn (m : ℕ) (v : Mode → ℝ) (hv : ∀ k, 0 ≤ v k) (k : Mode) :
    0 ≤ weighted m v k := mul_nonneg (pow_nonneg (nr _) _) (hv _)

def massOf {W : Finset Mode} (u : State W) := mass (positions W) (blocks u)

theorem mass_sum {W : Finset Mode} (u : State W) :
    massOf u = ∑ n : W, ∑ i, ‖u (i,n)‖^2 := by
  classical
  have inv (m : Mode) : mode (pair m) = m := by ext i; fin_cases i <;> rfl
  have inj : Function.Injective pair := fun a b h => by simpa only [inv] using congrArg mode h
  unfold massOf mass positions
  rw [Finset.sum_image inj.injOn,←Finset.sum_attach]
  apply Finset.sum_congr rfl; intro n _
  simp only [blocks,inv,dif_pos n.property,PiLp.norm_sq_eq_of_L2]
  rfl

private theorem change_window (W : Finset Mode) (v : Mode → ℝ) :
    ∑ k : W, v k = ∑ k ∈ W, v k := Finset.sum_attach W v

private theorem cell_bound {W : Finset Mode} (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : Fin 2 → Block) (B : Block) (u : State W) (p z : Pair W) :
    ‖((σ p.2:ℝ):ℂ)*((σ z.2:ℝ):ℂ)*(sob (d+1) p.2-sob (d+1) z.2)*entry A B p.1 z.1 p.2 z.2*u z‖
    ≤ constant d * (weighted (d+1) (envelope A B) (p.2.val-z.2.val) * rho z.2
      + weighted 1 (envelope A B) (p.2.val-z.2.val) * rho z.2^(d+1))*‖u z‖ := by
  have ff : |σ p.2| * |σ z.2| ≤ 1 := (mul_le_mul (hs _ p.2.property) (hs _ z.2.property) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have dij : ‖sob (d+1) p.2-sob (d+1) z.2‖ = |rho p.2^(d+1)-rho z.2^(d+1)| := by
    simp only [sob,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [norm_mul,dij,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ |rho p.2^(d+1)-rho z.2^(d+1)| * (envelope A B (p.2.val-z.2.val)*rho z.2) := by
      apply mul_le_mul _ (entry_bound _ _ _ _ _ _) (norm_nonneg _) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_right ff (abs_nonneg _)).trans_eq (one_mul _)
    _ = (|rho p.2^(d+1)-rho z.2^(d+1)| * rho z.2) * envelope A B (p.2.val-z.2.val) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (symbol_difference d p.2 z.2) (env_nn _ _ _)).trans_eq (by simp only [weighted,pow_one]; ring)

theorem pointwise {W : Finset Mode} (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : Fin 2 → Block) (B : Block) (u : State W) (p : Pair W) :
    ‖comm (sob (d+1)) σ A B u p‖ ≤ constant d *
      (convolution W (weighted (d+1) (envelope A B)) (weighted 1 (amplitude u)) p.2 +
       convolution W (weighted 1 (envelope A B)) (weighted (d+1) (amplitude u)) p.2) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => cell_bound d σ hs A B u p k).trans_eq ?_)
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  simp only [convolution,←Finset.sum_add_distrib,Finset.mul_sum]
  rw [←change_window]
  apply Finset.sum_congr rfl; intro k _
  simp only [weighted,pow_one,amplitude,dif_pos k.property,Fin.sum_univ_three]; ring

private theorem amp_bound {W : Finset Mode} (m : ℕ) (u : State W) :
    ∑ k ∈ W, (weighted m (amplitude u) k)^2 ≤ 3*massOf (multiplier (sob m) u) := by
  rw [←change_window,mass_sum,Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Comps)
    (fun _ => (1:ℝ)) (fun j => ‖u (j,k)‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin, Nat.smul_one_eq_cast] at H
  simp only [multiplier,norm_mul,sob,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (nr _) _),
    weighted,amplitude,dif_pos k.property,mul_pow,←Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left H (sq_nonneg (rho k^m))
  convert z using 1 <;> ring

/-- High/low inequality for the exact matrix commutator driving the differentiated finite PDE.
The coefficient norms are weighted Fourier l¹ moments and all solution norms are Sobolev l²
energies. The numerical constant does not depend on either the window or the smooth filter. -/
theorem tame {W : Finset Mode} (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : Fin 2 → Block) (B : Block) (u : State W)
    (lo : Summable (weighted 1 (envelope A B))) (hi : Summable (weighted (d+1) (envelope A B))) :
    massOf (comm (sob (d+1)) σ A B u) ≤ 18*(constant d)^2 *
      ((∑' h, weighted (d+1) (envelope A B) h)^2 * massOf (multiplier (sob 1) u) +
       (∑' h, weighted 1 (envelope A B) h)^2 * massOf (multiplier (sob (d+1)) u)) := by
  let v := amplitude u
  let a := envelope A B
  let f := convolution W (weighted (d+1) a) (weighted 1 v)
  let g := convolution W (weighted 1 a) (weighted (d+1) v)
  have hf := young W W (weighted (d+1) a) (weighted 1 v) (wnn _ _ (env_nn A B)) (wnn _ _ (amp_nn u)) hi
  have hg := young W W (weighted 1 a) (weighted (d+1) v) (wnn _ _ (env_nn A B)) (wnn _ _ (amp_nn u)) lo
  have fbound : ∑ k ∈ W, f k^2 ≤ (∑' h, weighted (d+1) a h)^2 * (3*massOf (multiplier (sob 1) u)) :=
    hf.trans (mul_le_mul_of_nonneg_left (amp_bound 1 u) (sq_nonneg _))
  have gbound : ∑ k ∈ W, g k^2 ≤ (∑' h, weighted 1 a h)^2 * (3*massOf (multiplier (sob (d+1)) u)) :=
    hg.trans (mul_le_mul_of_nonneg_left (amp_bound (d+1) u) (sq_nonneg _))
  have pt (i : Comps) (k : W) : ‖comm (sob (d+1)) σ A B u (i,k)‖^2 ≤
      2*(constant d)^2*(f k^2+g k^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (pointwise d σ hs A B u (i,k)) 2
    change _ ≤ (constant d*(f k+g k))^2 at h
    nlinarith only [h,mul_nonneg (sq_nonneg (constant d)) (sq_nonneg (f k-g k))]
  rw [mass_sum, Finset.sum_comm]
  calc
    _ ≤ ∑ i : Comps, ∑ k : W, 2*(constant d)^2*(f k^2+g k^2) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => pt i k
    _ = 6*(constant d)^2*((∑ k ∈ W, f k^2)+(∑ k ∈ W, g k^2)) := by
      rw [change_window W (fun k => 2*(constant d)^2*(f k^2+g k^2)),←Finset.mul_sum,Finset.sum_add_distrib]; simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add fbound gbound) (by positivity : 0 ≤ 6*(constant d)^2)).trans_eq (by dsimp only [a]; ring)

#print axioms tame

#print axioms entry_bound
end
end Schlafli.DifferentiatedGalerkinTame
