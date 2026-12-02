import Conformal49.NewtonOrbit
import Schlafli.FourConformalLocal

/-! Pass from the convergent sequence of genuine metric corrections to a
smooth map and a positive factor on the fixed inner ball. -/
namespace Conformal49.NewtonLimit
open Set Filter Metric PhysicalJetBounds NewtonFrame NewtonState NewtonPacket NewtonOrbit
open Schlafli Schlafli.FourDimReconstruction NashSmoothLimit
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 950000

private theorem local_series {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set E} (uo : IsOpen U) (f : E → Y) (sf : ContDiffOn ℝ ∞ f U)
    (p u : ℕ → E → Y) (sp : ∀ n, ContDiff ℝ ∞ (p n)) (hp : p 0 = 0)
    (step : ∀ n, p (n+1)=p n+u n) (ctrl : Controlled u) :
    ∃ F : E → Y, ContDiffOn ℝ ∞ F U ∧ ∀ x ∈ U,
      Tendsto (fun n => (f+p n) x) atTop (𝓝 (F x)) ∧
      Tendsto (fun n => fderiv ℝ (f+p n) x) atTop (𝓝 (fderiv ℝ F x)) := by
  have repr (n : ℕ) : p n = stage (0 : E → Y) u n := by
    induction n with
    | zero => funext x; rw [hp]; simp [stage]
    | succ n ih => rw [step,ih]; funext x; simp [stage,Finset.sum_range_succ,add_assoc]
  obtain ⟨sm,lim⟩ := seed_and_series (0 : E → Y) u contDiff_const ctrl
  let H := solution (0 : E → Y) u
  refine ⟨f+H,sf.add sm.contDiffOn,?_⟩
  intro x hx
  have sfx := (sf.contDiffAt (uo.mem_nhds hx)).differentiableAt (show 1 ≤ ord by simp [ord])
  have hv : Tendsto (fun n => p n x) atTop (𝓝 (H x)) := by simpa only [repr] using (lim x).1
  have hd : Tendsto (fun n => fderiv ℝ (p n) x) atTop (𝓝 (fderiv ℝ H x)) := by simpa only [repr] using (lim x).2
  refine ⟨tendsto_const_nhds.add hv,?_⟩
  change Tendsto (fun n => fderiv ℝ (fun y => f y+p n y) x) _ (𝓝 (fderiv ℝ (fun y => f y+H y) x))
  have stageD (n : ℕ) : fderiv ℝ (fun y => f y+p n y) x = fderiv ℝ f x+fderiv ℝ (p n) x :=
    fderiv_add sfx ((sp n).differentiable (by simp) x)
  have finalD : fderiv ℝ (fun y => f y+H y) x = fderiv ℝ f x+fderiv ℝ H x :=
    fderiv_add sfx (sm.differentiable (show 1 ≤ ord by simp [ord]) x)
  simp only [stageD,finalD]
  exact tendsto_const_nhds.add hd

theorem realized (s : Frame) (g : Target s) {A : ℕ → ℝ} (an : ∀ j, 0 ≤ A j) (gb : dataBounds s g A)
    {S : ℝ} {four : 4 ≤ S} (ok : Success s g S four) :
    ∃ (F : E → W) (a : E → ℝ), ContDiffOn ℝ ∞ F (ball 0 s.c) ∧ ContDiffOn ℝ ∞ a (ball 0 s.c) ∧
      (∀ x ∈ ball 0 s.c, 0 < a x) ∧ ∀ x ∈ ball 0 s.c, ∀ i j, metricEntry F a x i j = g.g x i j := by
  let p := orbit s g S four
  let inc := NewtonOrbit.step s g S four
  obtain ⟨F,sF,hF⟩ := local_series isOpen_ball s.F s.sf (fun n => field (p n)) (fun n => field (inc n))
    (fun n => field_smooth _) empty_field (field_step s g four) ok.field_sum
  obtain ⟨a,sa,ha⟩ := local_series isOpen_ball s.a s.sa (fun n => factor (p n)) (fun n => factor (inc n))
    (fun n => factor_smooth _) empty_factor (factor_step s g four) ok.factor_sum
  have cw (n : ℕ) : ball (0:E) s.c ⊆ window s n := by
    apply ball_subset_ball
    exact le_mul_of_one_le_right s.cpos.le (le_add_of_nonneg_right (by positivity))
  have cs : ball (0:E) s.c ⊆ ball 0 s.ρ := (cw 0).trans (in_source s 0)
  have sub : ball (0:E) s.c ⊆ ball 0 s.R := cs.trans (ball_subset_ball s.balls.2.2)
  have bd (n : ℕ) := band s g four n
  have p1 (n : ℕ) := (frequencies four n).2.1
  have e (n : ℕ) (i j : Fin 4) : JetsOn (window s n) (NewtonState.residual s g (p n) i j) 9
      (error s g (p n) n) := by
    let P := previous S n
    have bn := NewtonRawEstimates.residualCost_nn s an 9
    have pn := zero_le_one.trans (p1 n)
    apply measured (B := NewtonRawEstimates.residualCost s A 9*P^9) (mul_nonneg bn (pow_nonneg pn _)) _ i j
    intro u v k hk x hx
    have b := NewtonRawEstimates.residual_bound s g an gb (p n) (p1 n) (bd n) (ok.good n) 9 u v
    exact ScaledJets.plain b (p1 n) bn k hk x (in_source s n hx)
  refine ⟨F,a,sF.mono sub,sa.mono sub,?_,?_⟩
  · intro x hx
    apply s.lpos.trans_le (ge_of_tendsto' (ha x (sub hx)).1 _)
    intro n
    have cap := (NewtonPacket.jets (p n) (p1 n) (bd n) (level s) 0).2 0 le_rfl x (mem_univ _)
    simp only [norm_iteratedFDeriv_zero,Nat.zero_sub,pow_zero,mul_one,Real.norm_eq_abs] at cap
    have sz := size_nonneg (p n) (level s)
    have ℓ := (ok.good n).trans_le ((min_le_right ..).trans (min_le_right ..))
    have lc := (lt_div_iff₀ (show 0 < 1+cost 0 by linarith [cost_nonneg 0])).mp ℓ
    have lower := (abs_le.mp cap).1
    have base := s.positive x (cs hx)
    change s.l ≤ s.a x+factor (p n) x
    change size (p n) (level s)*(1+cost 0) < s.l at lc
    linarith
  · intro x hx i j
    have dir (i : Fin 4) : Tendsto (fun n => directional (background s (p n)) i x) atTop
        (𝓝 (directional F i x)) := ((ContinuousLinearMap.apply ℝ W (axis i)).continuous.tendsto _).comp (hF x (sub hx)).2
    have L : Tendsto (fun n => metricEntry (background s (p n)) (weight s (p n)) x i j) atTop
        (𝓝 (metricEntry F a x i j)) := ((ha x (sub hx)).1).mul ((dir i).inner (dir j))
    have V : Tendsto (fun n => NewtonState.residual s g (p n) i j x) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ ok.vanish
      intro n
      simpa only [norm_iteratedFDeriv_zero] using e n i j 0 (by decide) x (cw n hx)
    exact (sub_eq_zero.mp (tendsto_nhds_unique ((tendsto_const_nhds (x := g.g x i j)).sub L) V)).symm

end
end Conformal49.NewtonLimit
