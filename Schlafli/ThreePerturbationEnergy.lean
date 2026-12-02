import Schlafli.ThreePolynomialEnergy

namespace Schlafli.ThreePolynomialEnergy
noncomputable def meanTrace (M : Mat) : ℝ := (M 0 0 + M 1 1 + M 2 2)/3
def shift (M : Mat) (s : ℝ) : Mat := fun i j => if i = j then M i j - s else M i j
noncomputable def quadCoeff (B : Mat) : ℝ :=
  ((B 0 0)^2+(B 1 1)^2+(B 2 2)^2)/2 + B 0 1*B 1 0 + B 0 2*B 2 0 + B 1 2*B 2 1

private theorem centered_recurrence (B : Mat) (hB : B 2 2 = -B 0 0-B 1 1)
    (x : Point) (i : Fin 3) : act B (act B (act B x)) i =
    quadCoeff B * act B x i + B.det * x i := by
  rw [Matrix.det_fin_three]
  have indices : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases indices i with rfl|rfl|rfl <;> simp only [act, quadCoeff] <;> rw [hB] <;> ring

private theorem act_shift (M : Mat) (s : ℝ) (x : Point) :
    act M x = fun i => act (shift M s) x i + s*x i := by
  funext i
  have indices : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  rcases indices i with rfl|rfl|rfl <;> norm_num [act,shift,e02,e12,Ne.symm e02,Ne.symm e12] <;> ring

private theorem act_comb (B : Mat) (s : ℝ) (x y : Point) :
    act B (fun i => x i + s*y i) = fun i => act B x i + s*act B y i := by
  funext i
  unfold act
  ring

private theorem energy_comb (B : Mat) (p q s : ℝ) (x y z : Point) :
    energy B p q (fun i => x i + s*y i) z = energy B p q x z + s*energy B p q y z := by
  have hc (i : Fin 3) : component B p q (fun i => x i+s*y i) z i =
      component B p q x z i + s*component B p q y z i := by
    unfold component
    rw [act_comb, act_comb]
    unfold pairing
    ring
  unfold energy
  rw [hc,hc,hc]
  ring

/-- Every real three by three principal matrix is symmetrized by its centered
polynomial energy. Positivity requires a positive cubic discriminant. -/
theorem arbitrary_symmetrizes (M : Mat) (x y : Point) :
    let B := shift M (meanTrace M)
    energy B (quadCoeff B) B.det (act M x) y = energy B (quadCoeff B) B.det x (act M y) := by
  let s := meanTrace M
  let B := shift M s
  have hB : B 2 2 = -B 0 0-B 1 1 := by simp [B, s, shift, meanTrace]; ring
  change energy B (quadCoeff B) B.det (act M x) y = energy B (quadCoeff B) B.det x (act M y)
  rw [act_shift M s x, act_shift M s y]
  change energy B _ _ (fun i => act B x i + s*x i) y =
         energy B _ _ x (fun i => act B y i + s*y i)
  rw [energy_comb, symmetric B _ _ x (fun i => act B y i + s*y i), energy_comb,
    symmetric B _ _ (act B y) x, symmetric B _ _ y x,
    symmetrizes B _ _ (centered_recurrence B hB) x y]

/-- Open coefficient window, uniform in the matrix and covector. -/
theorem perturbed_lower (B : Mat) (p q : ℝ) (hp : 3/4 ≤ p) (hp' : p ≤ 1)
    (hq : q^2 ≤ 1/25) (x : Point) :
    (81/800 : ℝ)*squareNorm x ≤ energy B p q x x := by
  have p0 : 0 ≤ p := by linarith
  have p3 : (3/4 : ℝ)^3 ≤ p^3 := pow_le_pow_left₀ (by norm_num) hp 3
  have disc : 243/400 ≤ 4*p^3-27*q^2 := by nlinarith only [p3,hq]
  have x0 : 0 ≤ squareNorm x := by unfold squareNorm; positivity
  have hD := mul_le_mul_of_nonneg_right disc x0
  have hL := lower B p q p0 x
  have en : 0 ≤ energy B p q x x := by
    by_contra! neg
    nlinarith only [hL, hD, x0, mul_neg_of_pos_of_neg (show 0<p by linarith) neg]
  have hsmall := mul_le_mul_of_nonneg_right hp' en
  linarith

#print axioms arbitrary_symmetrizes
#print axioms perturbed_lower
end Schlafli.ThreePolynomialEnergy
