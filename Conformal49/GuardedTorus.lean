import Conformal49.GuardedFourier

/-! The exact periodic correction inherits two-scale estimates at every
order by using the one-derivative gain in the fixed-point equation. -/
namespace Conformal49.GuardedTorus
open Set Filter Metric TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open TorusGate VectorParametrix PhysicalJetBounds GuardedAtlas GuardedFourier
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

theorem response_step {x₀ : E} {b : ℝ} (d : BallChart.Chart x₀ b) (χ : RF)
    (sc : ContDiff ℝ ord (χ ∘ descend)) (n : ℕ) {A : ℝ} (an : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere),
      a.inner = b → IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      ∀ Q : ℝ, 1 ≤ Q → PacketBounds a 8 (n+1) Q A →
      ∀ h : Data, (∀ i, ContDiff ℝ ord (h i ∘ descend)) → ∀ B H : ℝ, 0 ≤ B → 0 ≤ H →
        ‖h‖ ≤ B → (∀ j, JetsOn univ (h j ∘ descend) n H) →
        ∀ i, JetsOn univ (FiniteAtlasResponse.combined a (cut χ h) i ∘ d.pos ∘ descend) (n+1)
          (C*(B*Q^(n+1)+H)) := by
  obtain ⟨X,xn,pull⟩ := PhysicalJetBounds.pullback (V := ℝ) isOpen_ball d.pos d.smooth d.inside (n+1)
  obtain ⟨P,pn,mult⟩ := JetAlgebra.multiplier χ sc n
  let D := factor A (n+1)+1
  have dn : 0 ≤ D := add_nonneg (factor_nonneg an _) zero_le_one
  refine ⟨X*4*D*(‖χ‖+P),by positivity,?_⟩
  intro Ω G a eqb op sg piv Q q1 w h sh B H bn hn low high i
  subst b
  have qp := (zero_le_one.trans q1 : 0 ≤ Q)
  let M := D*(‖χ‖*B*Q^(n+1)+P*H)
  have mn : 0 ≤ M := by dsimp only [M]; positivity
  have sF (j : Fin 4) : ContDiff ℝ ord (cut χ h j ∘ descend) := weighted_smooth _ _ sc (sh j)
  have reg (j : Fin 4) : ContDiffOn ℝ ord
      (FiniteAtlasResponse.error a (unitVector j) (cut χ h j) i) (ball x₀ a.inner) :=
    contDiffOn_infty.mpr fun k =>
      (FiniteAtlasResponse.gain a op sg piv (unitVector j) (cut χ h j)
        ((sF j).of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ k _) i).of_le
        (by exact_mod_cast Nat.le_succ k)
  have jb (j : Fin 4) : JetsOn (ball x₀ a.inner)
      (FiniteAtlasResponse.error a (unitVector j) (cut χ h j) i) (n+1) M :=
    GuardedFourier.error a op sg piv q1 an w j i _ (sF j) (mul_nonneg (norm_nonneg _) bn) (mul_nonneg pn hn)
      ((JetAlgebra.weighted_norm χ (h j)).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm h j).trans low) (norm_nonneg _)))
      (mult (h j) H hn (sh j) (high j))
  have js : JetsOn (ball x₀ a.inner) (FiniteAtlasResponse.combined a (cut χ h) i) (n+1) (4*M) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      JetAlgebra.finite_sum isOpen_ball reg jb
  have cap := pull _ (4*M) (by positivity) (ContDiffOn.sum fun j _ => reg j) js
  have pos : 0 ≤ B*Q^(n+1) := mul_nonneg bn (pow_nonneg qp _)
  have cross : ‖χ‖*B*Q^(n+1)+P*H ≤ (‖χ‖+P)*(B*Q^(n+1)+H) := by
    nlinarith only [mul_nonneg (norm_nonneg χ) hn,mul_nonneg pn pos]
  intro s hs x hx
  apply (cap s hs x hx).trans
  calc
    X*(4*M) = (X*4*D)*(‖χ‖*B*Q^(n+1)+P*H) := by dsimp only [M]; ring
    _ ≤ (X*4*D)*((‖χ‖+P)*(B*Q^(n+1)+H)) := mul_le_mul_of_nonneg_left cross (by positivity)
    _ = _ := by ring

theorem solution_jets {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere)
    (op : IsOpen Ω) (sg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {n : ℕ} {Q A : ℝ} (q1 : 1 ≤ Q) (an : 0 ≤ A) (w : PacketBounds a 8 n Q A)
    (F : Inputs) (sf : ∀ j, ContDiff ℝ ord (F j ∘ descend)) {B H : ℝ} (bn : 0 ≤ B) (hn : 0 ≤ H)
    (low : ∀ j, JetsOn univ (F j ∘ descend) 8 B)
    (high : ∀ j, JetsOn univ (F j ∘ descend) (n+8) H) (i : Fin 4) :
    JetsOn (ball x₀ a.inner) (FiniteDepthInverse.combined a F i) n (4*(factor A n*(B*Q^n+H))) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    JetAlgebra.finite_sum isOpen_ball (fun j => (FiniteDepthInverse.identity a op sg piv (unitVector j) (F j) (sf j)).1 i)
      (fun j => GuardedFourier.solution a op sg piv q1 an w j i _ (sf j) bn hn (low j) (high j))

theorem corrected {x₀ : E} {b : ℝ} (d : BallChart.Chart x₀ b) (χ : RF)
    (sc : ContDiff ℝ ord (χ ∘ descend)) (n : ℕ) {A : ℝ} (an : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere),
      a.inner = b → IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      ∀ Q : ℝ, 1 ≤ Q → PacketBounds a 8 n Q A →
      ∀ f h : Data, (∀ j, ContDiff ℝ ord (f j ∘ descend)) → (∀ j, ContDiff ℝ ord (h j ∘ descend)) →
      ‖h‖ ≤ 2*‖f‖ → (∀ i z, h i z + FiniteAtlasResponse.combined a (cut χ h) i (d.pos z) = f i z) →
      ∀ B H : ℝ, 0 ≤ B → 0 ≤ H → ‖f‖ ≤ B → (∀ j, JetsOn univ (f j ∘ descend) n H) →
        ∀ i, JetsOn univ (h i ∘ descend) n (C*(B*Q^n+H)) := by
  induction n with
  | zero =>
    refine ⟨2,by norm_num,?_⟩
    intro Ω G a eqb op sg piv Q q1 w f h sf sh size fix B H bn hn low high i s hs x _
    have : s = 0 := by omega
    subst s
    simp only [norm_iteratedFDeriv_zero,Function.comp_apply,pow_zero,mul_one]
    have z := ((h i).norm_coe_le_norm (descend x)).trans ((norm_le_pi_norm h i).trans size)
    linarith
  | succ n previous =>
    obtain ⟨P,pn,prev⟩ := previous
    obtain ⟨R,rn,resp⟩ := response_step d χ sc n an
    refine ⟨1+R*(2+P),by positivity,?_⟩
    intro Ω G a eqb op sg piv Q q1 w f h sf sh size fix B H bn hn low high i
    have wp : PacketBounds a 8 n Q A := fun s hs => w s (hs.trans (Nat.le_succ _))
    have hj := prev a eqb op sg piv Q q1 wp f h sf sh size fix B H bn hn low
      (fun j => lower_order (high j) (Nat.le_succ n))
    let D := B*Q^n+H
    let S := B*Q^(n+1)+H
    have qp := (zero_le_one.trans q1 : 0 ≤ Q)
    have dn : 0 ≤ D := by dsimp only [D]; positivity
    have sn : 0 ≤ S := by dsimp only [S]; positivity
    have ds : D ≤ S := add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (Nat.le_succ n)) bn) _
    have hs : H ≤ S := le_add_of_nonneg_left (mul_nonneg bn (pow_nonneg qp _))
    have bs : B*Q^(n+1) ≤ S := le_add_of_nonneg_right hn
    have rb := resp a eqb op sg piv Q q1 w h sh (2*B) (P*D) (by positivity) (mul_nonneg pn dn)
      (size.trans (mul_le_mul_of_nonneg_left low (by norm_num))) hj i
    have eqn : h i ∘ descend = f i ∘ descend -
        (FiniteAtlasResponse.combined a (cut χ h) i ∘ d.pos ∘ descend) := by
      funext x
      exact eq_sub_of_add_eq (fix i (descend x))
    have sr : ContDiff ℝ ord (FiniteAtlasResponse.combined a (cut χ h) i ∘ d.pos ∘ descend) := by
      subst b
      exact contDiff_infty.mpr fun k =>
        (FiniteAtlasResponse.response_gain a op sg piv d χ sc h
          (n := k) (fun j => (sh j).of_le (WithTop.coe_le_coe.mpr le_top)) i).of_le
          (by exact_mod_cast Nat.le_succ k)
    rw [eqn]
    have both := JetAlgebra.sub isOpen_univ (sf i).contDiffOn sr.contDiffOn (high i) rb
    intro j hj x hx
    apply (both j hj x hx).trans
    have mid : 2*B*Q^(n+1)+P*D ≤ (2+P)*S := by
      nlinarith only [bs,mul_le_mul_of_nonneg_left ds pn]
    calc
      H+R*(2*B*Q^(n+1)+P*D) ≤ S+R*((2+P)*S) := add_le_add hs (mul_le_mul_of_nonneg_left mid rn)
      _ = (1+R*(2+P))*S := by ring

end
end Conformal49.GuardedTorus
