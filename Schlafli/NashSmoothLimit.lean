import Schlafli.ThreeParameterMap
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Schlafli.NashSmoothLimit
open Filter
open scoped Topology
noncomputable section

/-- The actual smoothing scales have a uniformly geometric inverse, including the
first step. This gives bounds independent of how many Newton steps are taken. -/
theorem inverse_scale (θ : ℕ → ℝ) (base : 2 ≤ θ 0)
    (step : ∀ i, θ (i+1) = θ i ^ (3/2:ℝ)) :
    ∀ i, 2 ≤ θ i ∧ (θ i)⁻¹ ≤ (3/4:ℝ)^i*(θ 0)⁻¹ := by
  intro i
  induction i with
  | zero => exact ⟨base,by simp⟩
  | succ i IH =>
    obtain ⟨ht,hi⟩ := IH
    have htpos : 0 < θ i := by linarith
    have hsroot := Real.sq_sqrt htpos.le
    have hs : 4/3 ≤ Real.sqrt (θ i) := by nlinarith [Real.sqrt_nonneg (θ i)]
    have hr : θ (i+1) = θ i*Real.sqrt (θ i) := by
      rw [step,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add htpos,
        Real.rpow_one,← Real.sqrt_eq_rpow]
    have hg : 4/3 * θ i ≤ θ (i+1) := by
      rw [hr,mul_comm]; exact mul_le_mul_of_nonneg_left hs htpos.le
    have hnext : 2 ≤ θ (i+1) := by linarith
    refine ⟨hnext,?_⟩
    calc
      _ ≤ (4/3 * θ i)⁻¹ := inv_anti₀ (by positivity) hg
      _ = (3/4:ℝ)*(θ i)⁻¹ := by rw [mul_inv_rev]; ring
      _ ≤ (3/4:ℝ)*((3/4:ℝ)^i*(θ 0)⁻¹) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = _ := by rw [pow_succ]; ring

/-- A bound on the entire low-norm displacement, with an explicit constant
uniform in the initial cutoff and in the number of Newton steps. -/
theorem displacement_budget (θ : ℕ → ℝ) (base : 2 ≤ θ 0)
    (step : ∀ i, θ (i+1) = θ i ^ (3/2:ℝ)) (p : ℕ) :
    Summable (fun i => (θ i)⁻¹^(p+1)) ∧
    (∑' i, (θ i)⁻¹^(p+1)) ≤ 4*((θ 0)⁻¹^(p+1)) := by
  have geo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  have dom (i : ℕ) : (θ i)⁻¹^(p+1) ≤ (3/4:ℝ)^i*((θ 0)⁻¹^(p+1)) := by
    obtain ⟨hi,hr⟩ := inverse_scale θ base step i
    have ht : 0 ≤ (θ i)⁻¹ := inv_nonneg.mpr (by linarith)
    have hg0 : 0 ≤ (3/4:ℝ)^i := by positivity
    have hg1 : (3/4:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp : ((3/4:ℝ)^i)^(p+1) ≤ (3/4:ℝ)^i := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hg0 hg1) hg0).trans_eq (one_mul _)
    calc
      _ ≤ ((3/4:ℝ)^i*(θ 0)⁻¹)^(p+1) := pow_le_pow_left₀ ht hr _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hp (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
  have hsum := (geo.mul_right ((θ 0)⁻¹^(p+1))).of_nonneg_of_le
    (fun i => pow_nonneg (inv_nonneg.mpr (le_trans (by norm_num) (inverse_scale θ base step i).1)) _) dom
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' i : ℕ, (3/4:ℝ)^i*((θ 0)⁻¹^(p+1)) := hsum.tsum_le_tsum dom (geo.mul_right _)
    _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Any polynomial cost θ^r can be absorbed by one extra order of decay.
Rapid is expressed using ordinary natural powers so that it also applies when δ=0. -/
theorem summable_bernstein (θ δ : ℕ → ℝ) (base : 2 ≤ θ 0)
    (step : ∀ i, θ (i+1) = θ i ^ (3/2:ℝ)) (hd : ∀ i, 0 ≤ δ i)
    (rapid : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, θ i^m * δ i ≤ C)
    (r : ℕ) : Summable (fun i => θ i^r * δ i) := by
  obtain ⟨C,hC,h⟩ := rapid (r+1)
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).mul_right (C*(θ 0)⁻¹)
  apply Summable.of_nonneg_of_le _ _ hg
  · intro i
    have ht := (inverse_scale θ base step i).1
    exact mul_nonneg (pow_nonneg (by linarith) r) (hd i)
  · intro i
    obtain ⟨ht,hi⟩ := inverse_scale θ base step i
    have hp : 0 < θ i := by linarith
    calc
      θ i^r * δ i ≤ C*(θ i)⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ hp]
        simpa only [pow_succ,mul_right_comm] using h i
      _ ≤ C*((3/4:ℝ)^i*(θ 0)⁻¹) := mul_le_mul_of_nonneg_left hi hC
      _ = _ := by ring

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- One sum is smooth simultaneously at *every* order. The price in powers of
the cutoff may be different at each derivative order (e.g. Sobolev embedding). -/
theorem one_smooth_limit (θ δ : ℕ → ℝ) (base : 2 ≤ θ 0)
    (step : ∀ i, θ (i+1) = θ i ^ (3/2:ℝ)) (hd : ∀ i, 0 ≤ δ i)
    (rapid : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, θ i^m * δ i ≤ C)
    (u : ℕ → E → V) (hu : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (u i))
    (r : ℕ → ℕ) (B : ℕ → ℝ)
    (bern : ∀ j i x, ‖iteratedFDeriv ℝ j (u i) x‖ ≤ B j*(θ i^r j*δ i)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑' i, u i x) ∧
    ∀ j x, HasSum (fun i => iteratedFDeriv ℝ j (u i) x)
      (iteratedFDeriv ℝ j (fun y => ∑' i, u i y) x) := by
  let v := fun j i => B j*(θ i^r j*δ i)
  have hv (j : ℕ) : Summable (v j) :=
    (summable_bernstein θ δ base step hd rapid (r j)).mul_left (B j)
  have hb (j i : ℕ) (x : E) (_hj : (j:ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ j (u i) x‖ ≤ v j i := bern j i x
  refine ⟨contDiff_tsum hu (fun j _ => hv j) hb,?_⟩
  intro j x
  rw [iteratedFDeriv_tsum_apply hu (fun j _ => hv j) hb (k:=j) le_top x]
  exact ((hv j).of_norm_bounded _ (fun i => bern j i x)).hasSum

/-- The first jet of the *same finite partial sums* converges to the first jet
of the smooth sum; these limits feed the reduced geometric metric below. -/
theorem point_jet_of_partial_sums
    (u : ℕ → E → V) (hu : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (u i))
    (v₀ v₁ : ℕ → ℝ) (hv₀ : Summable v₀) (hv₁ : Summable v₁)
    (b₀ : ∀ i x, ‖iteratedFDeriv ℝ 0 (u i) x‖ ≤ v₀ i)
    (b₁ : ∀ i x, ‖iteratedFDeriv ℝ 1 (u i) x‖ ≤ v₁ i) (x : E) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, u i x) atTop (𝓝 (∑' i, u i x)) ∧
    Tendsto (fun n => fderiv ℝ (fun y => ∑ i ∈ Finset.range n, u i y) x) atTop
      (𝓝 (fderiv ℝ (fun y => ∑' i, u i y) x)) := by
  have hv (x : E) : Summable (fun i => u i x) :=
    hv₀.of_norm_bounded _ (fun i => by simpa only [norm_iteratedFDeriv_zero] using b₀ i x)
  have hb (i : ℕ) (x : E) : ‖fderiv ℝ (u i) x‖ ≤ v₁ i := by
    have hh := norm_iteratedFDerivWithin_one (𝕜:=ℝ) (u i) (uniqueDiffWithinAt_univ (x:=x))
    rw [iteratedFDerivWithin_univ,fderivWithin_univ] at hh
    rw [← hh]
    exact b₁ i x
  have diff (i : ℕ) : Differentiable ℝ (u i) := (hu i).differentiable (by simp)
  refine ⟨(hv x).hasSum.tendsto_sum_nat,?_⟩
  rw [fderiv_tsum_apply hv₁ diff hb (hv x) x]
  simp_rw [fderiv_sum (fun i _ => diff i x)]
  exact ((hv₁.of_norm_bounded _ (fun i => hb i x)).hasSum.tendsto_sum_nat)

open ThreePolynomialSeed ThreeParameterMap ParameterBlowup

/-- At every point, true first derivatives suffice to pass to the actual reduced
metric equation. The factors U,V enter via fderiv; only w enters by its value. -/
theorem reducedMap_limit (s : ℝ) (U : ℕ → Vec → Vec) (V : ℕ → Vec → Normal)
    (w : ℕ → Vec → ℝ) (u : Vec → Vec) (v : Vec → Normal) (a : Vec → ℝ)
    (x p q : Vec) (h : ℝ)
    (hu : Tendsto (fun i => fderiv ℝ (U i) x) atTop (𝓝 (fderiv ℝ u x)))
    (hv : Tendsto (fun i => fderiv ℝ (V i) x) atTop (𝓝 (fderiv ℝ v x)))
    (hw : Tendsto (fun i => w i x) atTop (𝓝 (a x)))
    (he : Tendsto (fun i => h-reducedMap s (U i) (V i) (w i) x p q) atTop (𝓝 0)) :
    reducedMap s u v a x p q = h := by
  let J := (Vec →L[ℝ] Vec) × (Vec →L[ℝ] Normal) × ℝ
  let F : J → ℝ := fun t => reduced s t.2.2 p q (t.1 p) (t.1 q)
    (t.2.1 p 0) (t.2.1 p 1) (t.2.1 q 0) (t.2.1 q 1)
  have hF : Continuous F := by
    dsimp only [F,J,reduced,dot]
    fun_prop
  have hJ := hu.prodMk_nhds (hv.prodMk_nhds hw)
  have hval : Tendsto (fun i => reducedMap s (U i) (V i) (w i) x p q) atTop
      (𝓝 (reducedMap s u v a x p q)) := hF.continuousAt.tendsto.comp hJ
  have hzero := tendsto_nhds_unique (tendsto_const_nhds.sub hval) he
  linarith

/-- Uniform control of all derivative orders of a sequence of actual functions.
The majorants may depend on the order. -/
def Controlled (u : ℕ → E → V) : Prop :=
  (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (u i)) ∧ ∃ v : ℕ → ℕ → ℝ,
    (∀ j, Summable (v j)) ∧ ∀ j i x, ‖iteratedFDeriv ℝ j (u i) x‖ ≤ v j i

omit [CompleteSpace V] in
theorem controlled_of_scale (θ δ : ℕ → ℝ) (base : 2 ≤ θ 0)
    (step : ∀ i, θ (i+1) = θ i ^ (3/2:ℝ)) (hd : ∀ i, 0 ≤ δ i)
    (rapid : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, θ i^m*δ i ≤ C)
    (u : ℕ → E → V) (hu : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (u i))
    (r : ℕ → ℕ) (B : ℕ → ℝ)
    (bern : ∀ j i x, ‖iteratedFDeriv ℝ j (u i) x‖ ≤ B j*(θ i^r j*δ i)) :
    Controlled u :=
  ⟨hu, fun j i => B j*(θ i^r j*δ i),
    fun j => (summable_bernstein θ δ base step hd rapid (r j)).mul_left _, bern⟩

def stage (seed : E → V) (u : ℕ → E → V) (n : ℕ) (x : E) : V :=
  seed x + ∑ i ∈ Finset.range n, u i x

def solution (seed : E → V) (u : ℕ → E → V) (x : E) : V :=
  seed x + ∑' i, u i x

theorem seed_and_series (seed : E → V) (u : ℕ → E → V)
    (hseed : ContDiff ℝ (↑(⊤ : ℕ∞)) seed) (b : Controlled u) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (solution seed u) ∧ ∀ x,
      Tendsto (fun n => stage seed u n x) atTop (𝓝 (solution seed u x)) ∧
      Tendsto (fun n => fderiv ℝ (stage seed u n) x) atTop (𝓝 (fderiv ℝ (solution seed u) x)) := by
  obtain ⟨hu,v,hv,hb⟩ := b
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑' i, u i x) :=
    contDiff_tsum hu (fun j _ => hv j) (fun j i x _ => hb j i x)
  refine ⟨hseed.add hs,?_⟩
  intro x
  obtain ⟨hp,hd⟩ := point_jet_of_partial_sums u hu (v 0) (v 1) (hv 0) (hv 1) (hb 0) (hb 1) x
  refine ⟨tendsto_const_nhds.add hp,?_⟩
  have hseed' := hseed.differentiable (by simp) x
  have hd' (n : ℕ) : DifferentiableAt ℝ (fun y => ∑ i ∈ Finset.range n, u i y) x :=
    DifferentiableAt.sum (fun i _ => (hu i).differentiable (by simp) x)
  change Tendsto (fun n => fderiv ℝ (fun y => seed y + ∑ i ∈ Finset.range n, u i y) x)
    atTop (𝓝 (fderiv ℝ (fun y => seed y + ∑' i, u i y) x))
  simp_rw [fderiv_add hseed' (hd' _),fderiv_add hseed' (hs.differentiable (by simp) x)]
  exact (tendsto_const_nhds (f:=atTop) (x:=fderiv ℝ seed x)).add hd

/-- All stages live on the same domain. Their metric residuals converge to zero
on D, and their three correction series have summable derivative majorants.
The smooth sum from the given seed solves the actual metric equation there. -/
theorem solve_from_series (s : ℝ) (D : Set Vec) (h : Vec → Vec → Vec → ℝ)
    (U₀ : Vec → Vec) (V₀ : Vec → Normal) (w₀ : Vec → ℝ)
    (U : ℕ → Vec → Vec) (V : ℕ → Vec → Normal) (w : ℕ → Vec → ℝ)
    (su : ContDiff ℝ (↑(⊤ : ℕ∞)) U₀) (sv : ContDiff ℝ (↑(⊤ : ℕ∞)) V₀)
    (sw : ContDiff ℝ (↑(⊤ : ℕ∞)) w₀) (bu : Controlled U) (bv : Controlled V) (bw : Controlled w)
    (err : ∀ x ∈ D, ∀ p q, Tendsto (fun n =>
      h x p q - reducedMap s (stage U₀ U n) (stage V₀ V n) (stage w₀ w n) x p q) atTop (𝓝 0)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (solution U₀ U) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (solution V₀ V) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞)) (solution w₀ w) ∧ ∀ x ∈ D, ∀ p q,
      reducedMap s (solution U₀ U) (solution V₀ V) (solution w₀ w) x p q = h x p q := by
  obtain ⟨cu,du⟩ := seed_and_series U₀ U su bu
  obtain ⟨cv,dv⟩ := seed_and_series V₀ V sv bv
  obtain ⟨cw,dw⟩ := seed_and_series w₀ w sw bw
  exact ⟨cu,cv,cw,fun x hx p q => reducedMap_limit _ _ _ _ _ _ _ x p q _
    (du x).2 (dv x).2 (dw x).1 (err x hx p q)⟩

#print axioms controlled_of_scale
#print axioms solve_from_series
#print axioms displacement_budget
#print axioms inverse_scale
#print axioms summable_bernstein
#print axioms one_smooth_limit
#print axioms point_jet_of_partial_sums
#print axioms reducedMap_limit
end
end Schlafli.NashSmoothLimit
