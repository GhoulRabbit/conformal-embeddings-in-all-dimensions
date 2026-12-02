import Schlafli.DifferentiatedGalerkinSharp

namespace Schlafli.DifferentiatedGalerkinSharpBounds
open Set MeasureTheory UnitAddTorus PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed DifferentiatedGalerkinData
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def smass (m : ℕ) (f : Field) (k : Mode) := (rho k^m*‖coeff k f‖)^2
def normSq (m : ℕ) (f : Field) := ∑' k, smass m f k
def intSq (f : Field) := ∫ x : Space, ‖f x‖^2
def sourceSq (m : ℕ) (f : Comps → Field) := ∑ i, normSq m (f i)

theorem force (m : ℕ) {W : Finset Mode} (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (f : Comps → Field) (hf : ∀ i, Summable (smass m (f i))) :
    sobMass m (TorusEvolutionEnergy.force (W:=W) σ f) ≤ sourceSq m f := by
  unfold sobMass; rw [mass_sum,Finset.sum_comm]
  apply Finset.sum_le_sum; intro i _
  have rr (k : Mode) : 0≤rho k := by unfold rho; positivity
  calc
    _ ≤ ∑ k : W, smass m (f i) k := by
      apply Finset.sum_le_sum; intro k _
      simp only [multiplier,sob,TorusEvolutionEnergy.force,norm_mul,Complex.norm_real,Real.norm_eq_abs,smass,
        abs_of_nonneg (pow_nonneg (rr _) _)]
      apply pow_le_pow_left₀ (mul_nonneg (pow_nonneg (rr _) _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hs _ k.property) (norm_nonneg _)).trans_eq (one_mul _)) (pow_nonneg (rr _) _)
    _ = ∑ k∈W, smass m (f i) k := Finset.sum_attach W (smass m (f i))
    _ ≤ _ := (hf i).sum_le_tsum _ (fun k _ => sq_nonneg _)

private theorem pars (f : Field) : HasSum (fun k => ‖coeff k f‖^2) (intSq f) := by
  have h := hasSum_sq_mFourierCoeff (d:=Fin 2) (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp,←coeff_integral] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume f] with x hx
  rw [hx]

private theorem pow_sum (k : Mode) (p : ℕ) :
    (rho k)^p ≤ (3:ℝ)^p * (1+∑ j, |(k j:ℝ)|^p) := by
  let a := |(k 0:ℝ)|
  let b := |(k 1:ℝ)|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  let M := max 1 (max a b)
  have aM : a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have bM : b ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have oM : 1 ≤ M := le_max_left _ _
  have rr : rho k ≤ 3*M := by
    change 1+∑ j, |(k j:ℝ)| ≤ _
    rw [Fin.sum_univ_two]; change 1+(a+b) ≤ _; linarith
  have nn : 0≤rho k := by unfold rho; positivity
  have mw : M^p ≤ 1+(a^p+b^p) := by
    dsimp [M]; rcases le_total (max a b) 1 with h|h
    · rw [max_eq_left h,one_pow]; linarith [pow_nonneg ha p,pow_nonneg hb p]
    · rw [max_eq_right h]; rcases le_total a b with h|h
      · rw [max_eq_right h]; linarith [pow_nonneg ha p]
      · rw [max_eq_left h]; linarith [pow_nonneg hb p]
  rw [Fin.sum_univ_two]
  exact (pow_le_pow_left₀ nn rr p).trans ((mul_pow (3:ℝ) M p).trans_le (mul_le_mul_of_nonneg_left mw (by positivity)))

/-- No derivative loss: only the two pure derivatives of the same order m enter the
Hᵐ bound. The integrals are physical-space Haar L² energies. -/
theorem spectral_of_pure (m : ℕ) (f : Field) (D : Fin 2 → Field)
    (hd : ∀ j k, coeff k (D j) = (k j:ℂ)^m * coeff k f) :
    Summable (smass m f) ∧ normSq m f ≤ (3:ℝ)^(2*m)*(intSq f+∑ j, intSq (D j)) := by
  have iden (k : Mode) (j : Fin 2) : ‖coeff k (D j)‖^2 = |(k j:ℝ)|^(2*m)*‖coeff k f‖^2 := by
    rw [hd,norm_mul,norm_pow,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,mul_pow,←pow_mul,Nat.mul_comm m 2]
  have hs : HasSum (fun k => (3:ℝ)^(2*m)*(‖coeff k f‖^2+∑ j,‖coeff k (D j)‖^2))
      ((3:ℝ)^(2*m)*(intSq f+∑ j,intSq (D j))) :=
    ((pars f).add (hasSum_sum fun j (_ : j∈(Finset.univ : Finset (Fin 2))) => pars (D j))).mul_left _
  have point (k : Mode) : smass m f k ≤ (3:ℝ)^(2*m)*(‖coeff k f‖^2+∑ j, ‖coeff k (D j)‖^2) := by
    simp only [smass,mul_pow,←pow_mul,Nat.mul_comm m 2,iden]
    exact (mul_le_mul_of_nonneg_right (pow_sum k (2*m)) (sq_nonneg _)).trans_eq (by rw [←Finset.sum_mul]; ring)
  have sm := hs.summable.of_nonneg_of_le (fun k => sq_nonneg _) point
  exact ⟨sm,(sm.tsum_le_tsum point hs.summable).trans_eq hs.tsum_eq⟩

theorem measured (m : ℕ) (f : Field) {P : ℝ} (hf : PureBound m f P) :
    Summable (smass m f) ∧ normSq m f ≤ (3:ℝ)^(2*m+1)*P^2 := by
  choose V init high deriva using hf.pure
  have identity (j : Fin 2) (k : Mode) (l : ℕ) (hl : l≤m) :
      coeff k (V j l) = (k j:ℂ)^l * coeff k f := by
    induction l with
    | zero => simp [init]
    | succ l ih => rw [partial_coeff (partial_of_pointwise (deriva j l (by omega))) k,ih (by omega),pow_succ']; ring
  have bound := spectral_of_pure m f (fun j => V j m) (fun j k => identity j k m le_rfl)
  have sup (g : Field) (hg : ‖g‖≤P) : intSq g ≤ P^2 := by
    have hn (x : Space) : ‖‖g x‖^2‖ ≤ P^2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖g x‖)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((g.norm_coe_le_norm x).trans hg) _
    have hx := norm_integral_le_of_norm_le_const (μ:= (volume : Measure Space)) (Filter.Eventually.of_forall hn)
    simp only [measureReal_univ_eq_one,mul_one] at hx
    exact (le_abs_self _).trans hx
  refine ⟨bound.1,bound.2.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (add_le_add (sup f hf.zeroth)
    (Finset.sum_le_sum fun j (_ : j∈(Finset.univ : Finset (Fin 2))) => sup _ (high j))) (by positivity : (0:ℝ)≤3^(2*m))
  refine h.trans_eq ?_; simp [Fin.sum_univ_two,pow_succ]; ring

abbrev Channel := Comps × Comps × Fin 3
def channel (A : Fin 2 → Block) (B : Block) (k : Channel) : Field :=
  ![B k.1 k.2.1,A 0 k.1 k.2.1,A 1 k.1 k.2.1] k.2.2

private theorem channel_point (m : ℕ) (A : Fin 2 → Block) (B : Block) (k : Mode) :
    (weighted m (envelope A B) k)^2 ≤ (1+2*Real.pi)^2*27*
      ∑ z : Channel, smass m (channel A B z) k := by
  let Y (z : Channel) := rho k^m*‖coeff k (channel A B z)‖
  let C := 1+2*Real.pi
  have rnn : 0≤rho k := by unfold rho; positivity
  have co : 1≤C := by dsimp [C]; linarith [Real.pi_pos]
  have ti : 2*Real.pi≤C := by dsimp [C]; linarith
  have b (i j : Comps) : rho k^m*scalarSize A B i j k ≤ C*∑ t : Fin 3, Y (i,j,t) := by
    rw [Fin.sum_univ_three]; dsimp [Y,channel,scalarSize]
    have b₁ := mul_le_mul_of_nonneg_right co (norm_nonneg (coeff k (B i j)))
    have b₂ := mul_le_mul_of_nonneg_right ti (norm_nonneg (coeff k (A 0 i j)))
    have b₃ := mul_le_mul_of_nonneg_right ti (norm_nonneg (coeff k (A 1 i j)))
    have o := mul_le_mul_of_nonneg_left (add_le_add b₁ (add_le_add b₂ b₃)) (pow_nonneg rnn m)
    linarith only [o]
  have p : weighted m (envelope A B) k ≤ C * ∑ z : Channel, Y z := by
    simp only [weighted,envelope,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    simpa only [Finset.mul_sum] using b i j
  have y := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Channel) (fun _ => (1:ℝ)) Y
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.smul_one_eq_cast] at y
  have n : 0≤weighted m (envelope A B) k := by unfold weighted envelope scalarSize; positivity
  refine (pow_le_pow_left₀ n p 2).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  convert y using 1

theorem matrix_spectral (m : ℕ) (A : Fin 2 → Block) (B : Block)
    (hs : ∀ z : Channel, Summable (smass m (channel A B z))) :
    Summable (fun k => (weighted m (envelope A B) k)^2) ∧
      DifferentiatedGalerkinSharp.coefficientEnergy m A B ≤ (1+2*Real.pi)^2*27*
        ∑ z : Channel, normSq m (channel A B z) := by
  have hn := (hasSum_sum fun z (_ : z∈(Finset.univ : Finset Channel)) => (hs z).hasSum).mul_left ((1+2*Real.pi)^2*27)
  have sm := hn.summable.of_nonneg_of_le (fun k => sq_nonneg _) (channel_point m A B)
  exact ⟨sm,(sm.tsum_le_tsum (channel_point m A B) hn.summable).trans_eq hn.tsum_eq⟩

def coefSup (m : ℕ) (P : ℝ) := (1+2*Real.pi)^2*27*(27*((3:ℝ)^(2*m+1)*P^2))
def forcingSup (m : ℕ) (P : ℝ) := 3*((3:ℝ)^(2*m+1)*P^2)

/-- At high order a common physical bound for normalized pure m-th derivatives of
the coefficients is enough. There are no m+1, m+2, or m+3 derivatives on the right. -/
theorem matrix_of_pure (m : ℕ) (A : Fin 2 → Block) (B : Block) {P : ℝ}
    (ha : ∀ j i l, PureBound m (A j i l) P) (hb : ∀ i l, PureBound m (B i l) P) :
    Summable (fun k => (weighted m (envelope A B) k)^2) ∧
      DifferentiatedGalerkinSharp.coefficientEnergy m A B ≤ coefSup m P := by
  have hy (z : Channel) : PureBound m (channel A B z) P := by
    obtain ⟨i,j,t⟩ := z
    fin_cases t <;> first | exact hb _ _ | exact ha 0 _ _ | exact ha 1 _ _
  have h := matrix_spectral m A B fun z => (measured m _ (hy z)).1
  refine ⟨h.1,h.2.trans ?_⟩
  have cnt := Finset.sum_le_sum fun z (_ : z∈(Finset.univ : Finset Channel)) => (measured m _ (hy z)).2
  refine (mul_le_mul_of_nonneg_left cnt (by positivity : 0≤(1+2*Real.pi)^2*27)).trans_eq ?_
  simp [coefSup,Channel]

theorem force_of_pure (m : ℕ) {W : Finset Mode} (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (f : Comps → Field) {P : ℝ} (hf : ∀ i, PureBound m (f i) P) :
    sobMass m (TorusEvolutionEnergy.force (W:=W) σ f) ≤ forcingSup m P := by
  refine (force m σ hs f (fun i => (measured m _ (hf i)).1)).trans ?_
  have sum := Finset.sum_le_sum fun i (_ : i∈(Finset.univ : Finset Comps)) => (measured m _ (hf i)).2
  exact sum.trans_eq (by simp [forcingSup])

#print axioms matrix_of_pure
#print axioms force_of_pure

#print axioms measured
#print axioms force
end
end Schlafli.DifferentiatedGalerkinSharpBounds
