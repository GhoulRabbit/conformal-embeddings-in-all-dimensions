import Schlafli.DifferentiatedGalerkinOrdinaryChosen
import Schlafli.PhysicalChartExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.DifferentiatedGalerkinChartPullback
open Set ParameterVariation GlobalPeriodicBounds GlobalPeriodicInput PhysicalChartExtension PeriodicBallChart
open DifferentiatedGalerkinOrdinaryChosen
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 700000

def φ (p : GlobalPeriodicInput.P) : T := physical (chart p)

private theorem form (p : GlobalPeriodicInput.P) :
    φ p=affineInverse (localCoordinate p.1,localCoordinate p.2.1,localCoordinate p.2.2) := by
  change affineInverse (_,periodic.lift (p.2.1:UnitAddCircle),periodic.lift (p.2.2:UnitAddCircle))=_
  rw [Function.Periodic.lift_coe,Function.Periodic.lift_coe];rfl

private def translation (p : GlobalPeriodicInput.P) : GlobalPeriodicInput.P :=
  ((⌊p.1⌋:ℤ),((⌊p.2.1⌋:ℤ),(⌊p.2.2⌋:ℤ)))
private def fundamental (p : GlobalPeriodicInput.P) : GlobalPeriodicInput.P :=
  (Int.fract p.1,Int.fract p.2.1,Int.fract p.2.2)

private theorem translate (p : GlobalPeriodicInput.P) : φ ∘ (·+translation p)=φ := by
  funext r
  have e (v : ℝ) (j : ℤ) : localCoordinate (v+j)=localCoordinate v := by
    simpa using periodic.int_mul j v
  simp only [Function.comp_apply,form,translation,Prod.fst_add,Prod.snd_add,e]

/-- All derivatives of this one fixed trigonometric chart have stage-independent
uniform sup norms; reducing modulo the period works for derivatives of every order. -/
theorem chart_bounds (m : ℕ) : ∃ L : ℝ, 1≤L ∧ ∀ j, j≤m → ∀ p, ‖iteratedFDeriv ℝ j φ p‖≤L := by
  let K := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  have compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have e (j : ℕ) := compact.exists_bound_of_continuousOn
    ((physical_smooth.continuous_iteratedFDeriv (m:=j) (WithTop.coe_le_coe.mpr le_top)).continuousOn)
  choose C c using e
  let L := 1+∑ j∈Finset.range (m+1), |C j|
  have l : 1≤L := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  refine ⟨L,l,fun j jm p => ?_⟩
  have fract (x : ℝ) : Int.fract x∈Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have fp : fundamental p∈K := ⟨fract _,fract _,fract _⟩
  have ep : fundamental p+translation p=p := Prod.ext (Int.fract_add_floor _) (Prod.ext (Int.fract_add_floor _) (Int.fract_add_floor _))
  have deriv := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=φ) j (translation p) (fundamental p)
  change iteratedFDeriv ℝ j (φ ∘ (·+translation p)) (fundamental p)=_ at deriv
  rw [translate,ep] at deriv
  rw [←deriv]
  have abs := Finset.single_le_sum (f:=fun k => |C k|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le jm))
  have es := (c j (fundamental p) fp).trans (le_abs_self _) |>.trans abs
  exact es.trans (le_add_of_nonneg_left zero_le_one)

/-- Uniform composition estimate for the actual sampling map. The input estimate
is only needed on the fixed physical closed ball of radius 1/3; chart, stage,
time and observation point never change the multiplicative constant. -/
theorem sample_bound (m : ℕ) : ∃ D : ℝ, 0≤D ∧
    ∀ {R : ℝ} (hR : 1/3<R) (F : T → ℝ) (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R))
      {B : ℝ}, 0≤B → (∀ j, j≤m → ∀ p∈Metric.closedBall (0:T) (1/3), ‖iteratedFDeriv ℝ j F p‖≤B) →
      ∀ p, ‖iteratedFDeriv ℝ m (GlobalPeriodicInput.pull (sample hR F hF).val) p‖ ≤ D*B := by
  obtain ⟨L,hl,chartBd⟩ := chart_bounds m
  refine ⟨‖Complex.ofRealCLM‖*(m.factorial:ℝ)*L^m,by have := hl;positivity,?_⟩
  intro R hR F hF B bn bd p
  have phiSm : ContDiff ℝ ∞ φ := physical_smooth
  have image (x : GlobalPeriodicInput.P) : φ x∈Metric.closedBall (0:T) (1/3) := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using global_physical_bound (chart x)
  have ins (x : GlobalPeriodicInput.P) : φ x∈Metric.ball (0:T) R :=
    (Metric.closedBall_subset_ball hR) (image x)
  let O := Metric.ball (0:T) R
  have op : IsOpen O := Metric.isOpen_ball
  have es := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (s:=univ) (t:=O) hF phiSm.contDiffOn (n:=m)
    (WithTop.coe_le_coe.mpr le_top) op.uniqueDiffOn uniqueDiffOn_univ (fun x _ => ins x) (mem_univ p)
    (C:=B) (D:=L) (fun j jm => by rw [iteratedFDerivWithin_of_isOpen j op (ins p)];exact bd j jm _ (image p))
    (fun j pos jm => by rw [iteratedFDerivWithin_univ];exact (chartBd j jm p).trans (le_self_pow₀ hl (by omega)))
  rw [iteratedFDerivWithin_univ] at es
  have reg := (hF.contDiffAt (op.mem_nhds (ins p))).comp p phiSm.contDiffAt
  change ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ (F ∘ φ)) p‖≤_
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left reg (WithTop.coe_le_coe.mpr le_top)]
  exact (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left es (norm_nonneg _)).trans_eq (by ring))

/-- Preserve an arbitrary amplitude h (including h=0) and slope one under the
specific nonlinear periodization used by PhysicalChartExtension. -/
theorem weighted (m : ℕ) (C : ℕ → ℝ) (nn : ∀ j,0≤C j) :
    ∃ D : ℝ, 0≤D ∧ ∀ {R : ℝ} (hR : 1/3<R) (F : T → ℝ) (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R))
      (T₀ h : ℝ), 1≤T₀ → 0≤h →
      (∀ j, j≤m → ∀ p∈Metric.closedBall (0:T) (1/3), ‖iteratedFDeriv ℝ j F p‖≤C j*T₀^j*h) →
      ∀ a b : ℝ, upper a b (sample hR F hF) m (D*T₀^m*h) := by
  obtain ⟨D,dn,bd⟩ := sample_bound m
  let H := ∑ j∈Finset.range (m+1), C j
  have hn : 0≤H := Finset.sum_nonneg fun j _ => nn j
  refine ⟨D*H,mul_nonneg dn hn,?_⟩
  intro R hR F hF T₀ h tpos hpos est a b x t ht
  have tn := zero_le_one.trans tpos
  have bound (j) (jm : j≤m) (p) (hp : p∈Metric.closedBall (0:T) (1/3)) : ‖iteratedFDeriv ℝ j F p‖≤ H*T₀^m*h := by
    apply (est j jm p hp).trans
    apply mul_le_mul_of_nonneg_right _ hpos
    exact mul_le_mul (Finset.single_le_sum (f:=C) (fun k _ => nn k) (Finset.mem_range.mpr (Nat.lt_succ_of_le jm)))
      (pow_le_pow_right₀ tpos jm) (pow_nonneg tn _) hn
  exact (bd hR F hF (mul_nonneg (mul_nonneg hn (pow_nonneg tn _)) hpos) bound (t,x)).trans_eq (by ring)

#print axioms weighted
end
end Schlafli.DifferentiatedGalerkinChartPullback
