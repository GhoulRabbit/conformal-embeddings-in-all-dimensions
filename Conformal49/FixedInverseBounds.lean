import Conformal49.ExactReducedSolve
import Conformal49.PhysicalModeEstimates

/-! Derivative estimates for one exact solve, at all orders at once.
At a fixed background the reduced inverse loses at most nine physical
derivatives, with a core and constants independent of the forcing. -/
namespace Conformal49.FixedInverseBounds
open Set Filter Matrix TorusFourier PeriodicParametrix RegularizedModes
open PhysicalJetBounds TorusGate VectorParametrix
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff
noncomputable section

variable {G : E → W} {x₀ : E} {b ρ : ℝ} (a : Blocks G x₀ b) (d : BallChart.Chart x₀ b) (χ : RF)

private theorem zero_response : response a d χ 0 = 0 := by
  have zf : weighted χ 0 = 0 := by ext; simp [weighted]
  funext i; ext z
  change (∑ j, error (a j) (weighted χ 0) i (d.pos z)) = 0
  rw [zf]; apply Finset.sum_eq_zero; intro j _
  simpa only [sub_self] using ParametrixContinuity.error_sub (a j) 0 0 i (d.inside z)

theorem norm_correct
    (small : ∀ h k : Data, ‖response a d χ h - response a d χ k‖ ≤ (1/2:ℝ)*‖h-k‖)
    {f h : Data} (inv : ∀ z i, h i z + response a d χ h i z = f i z) :
    ‖h‖ ≤ 2*‖f‖ := by
  have low := small h 0
  rw [zero_response,sub_zero,sub_zero] at low
  have eq : h = f-response a d χ h := by
    funext i; ext z; change h i z = f i z - response a d χ h i z
    linarith [inv z i]
  have hn := norm_sub_le f (response a d χ h)
  rw [← eq] at hn
  linarith

private def data (q : BallChart.Chart x₀ ρ) (f : Fin 4 → E → ℝ)
    (sf : ∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) : Data := fun i =>
  ⟨f i ∘ q.pos,(sf i).continuousOn.comp_continuous q.continuous q.inside⟩

private theorem data_smooth (q : BallChart.Chart x₀ ρ) (f : Fin 4 → E → ℝ)
    (sf : ∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) (i : Fin 4) :
    ContDiff ℝ ord (data q f sf i ∘ descend) :=
  (sf i).comp_contDiff q.smooth (fun x => q.inside (descend x))

private theorem estimate (q : BallChart.Chart x₀ ρ) (sχ : ContDiff ℝ ord (χ ∘ descend))
    (small : ∀ h k : Data, ‖response a d χ h - response a d χ k‖ ≤ (1/2:ℝ)*‖h-k‖)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin 4 → E → ℝ,
      ∀ (sf : ∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) (h : Data),
      (∀ i, ContDiff ℝ ord (h i ∘ descend)) →
      (∀ z i, h i z + response a d χ h i z = data q f sf i z) →
      ∀ B : ℝ, 0 ≤ B → (∀ i, JetsOn (Metric.ball x₀ ρ) (f i) (n+9) B) →
        ∀ i, JetsOn (Metric.ball x₀ b) (sol a (cut χ h) i) n (C*B) := by
  obtain ⟨P,pn,pull⟩ := pullback (V := ℝ) Metric.isOpen_ball q.pos q.smooth q.inside (n+9)
  obtain ⟨A,an,err⟩ := PhysicalModeEstimates.response a d χ (n+9)
  obtain ⟨W,wn,weight⟩ := JetAlgebra.multiplier χ sχ (n+9)
  obtain ⟨S,sn,solv⟩ := PhysicalModeEstimates.solution a n
  refine ⟨S*(W*(P+2*A)),by positivity,?_⟩
  intro f sf h sh inv B hB bd
  have db : ‖data q f sf‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    apply (ContinuousMap.norm_le _ hB).mpr
    intro z
    simpa only [data,ContinuousMap.coe_mk,Function.comp_apply,norm_iteratedFDeriv_zero] using
      bd i 0 (Nat.zero_le _) (q.pos z) (q.inside z)
  have hh : ‖h‖ ≤ 2*B := (norm_correct a d χ small inv).trans (mul_le_mul_of_nonneg_left db (by norm_num))
  have hb (i : Fin 4) : JetsOn univ (h i ∘ descend) (n+9) ((P+2*A)*B) := by
    have identity : (h i ∘ descend) = (data q f sf i ∘ descend) - (response a d χ h i ∘ descend) := by
      funext x
      change h i (descend x) = data q f sf i (descend x)-response a d χ h i (descend x)
      linarith [inv (descend x) i]
    rw [identity]
    have df : JetsOn univ (data q f sf i ∘ descend) (n+9) (P*B) := pull _ _ hB (sf i) (bd i)
    have sub := JetAlgebra.sub isOpen_univ (data_smooth q f sf i).contDiffOn
      (response_smooth a d χ h i).contDiffOn df (err h i)
    intro m hm x hx
    apply (sub m hm x hx).trans
    have le := mul_le_mul_of_nonneg_left hh an
    linarith
  have ws (i : Fin 4) := weighted_smooth χ (h i) sχ (sh i)
  have wb (i : Fin 4) := weight (h i) ((P+2*A)*B) (by positivity) (sh i) (hb i)
  intro i
  simpa only [mul_assoc] using solv (cut χ h) _ (by positivity) ws wb i

/-- The domain of the physical identity and the domain of the output estimates
are recorded separately because only the former uses the inner cutoff. -/
def ExactOn (G : E → W) (x₀ : E) (b ρ t : ℝ) : Prop :=
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ f : Fin 4 → E → ℝ,
      (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (Metric.ball x₀ b)) ∧
        (∀ x ∈ Metric.ball x₀ t, ∀ i, reducedOperator G u x i = f i x) ∧
        ∀ n (B : ℝ), 0 ≤ B → (∀ i, JetsOn (Metric.ball x₀ ρ) (f i) (n+9) B) →
          ∀ i, JetsOn (Metric.ball x₀ b) (u i) n (C n*B)

theorem fixed_gate {x₀ : E} {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (d : BallChart.Chart x₀ b) (q : BallChart.Chart x₀ ρ) (χ : RF)
    (sχ : ContDiff ℝ ord (χ ∘ descend)) (nχ : (χ : Torus → ℝ) =ᶠ[𝓝 (descend x₀)] (fun _ => 1)) :
    ∃ t > 0, t ≤ min b ρ ∧ ∀ {G : E → W} (a : Blocks G x₀ b),
      (∀ h k : Data, ‖response a d χ h - response a d χ k‖ ≤ (1/2:ℝ)*‖h-k‖) →
      ExactOn G x₀ b ρ t := by
  have gate : ∀ᶠ x in 𝓝 x₀, χ (descend x) = 1 :=
    (PeriodicJets.quotient.continuous.continuousAt (x := x₀)).tendsto nχ
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp ((gate.and d.identity_near).and q.identity_near)
  let t := min s (min b ρ)
  refine ⟨t,lt_min hs (lt_min hb hρ),min_le_right _ _,?_⟩
  intro G a contract
  choose C nn bound using estimate a d χ q sχ contract
  refine ⟨C,nn,?_⟩
  intro f sf
  obtain ⟨h,sh,inv⟩ := ExactReducedSolve.correct a d χ contract (data q f sf) (data_smooth q f sf)
  have input (i : Fin 4) : ContDiff ℝ ord (cut χ h i ∘ descend) := weighted_smooth χ _ sχ (sh i)
  obtain ⟨su,solves⟩ := VectorParametrix.identity a (cut χ h) input
  refine ⟨sol a (cut χ h),su,?_,fun n => bound n f sf h sh inv⟩
  intro x hx i
  have xx := sub (Metric.ball_subset_ball (min_le_left s (min b ρ)) hx)
  have cx : χ (descend x) = 1 := xx.1.1
  have dx : d.pos (descend x) = x := xx.1.2
  have qx : q.pos (descend x) = x := xx.2
  have inb := Metric.ball_subset_ball ((min_le_right s (min b ρ)).trans (min_le_left b ρ)) hx
  rw [solves x inb i]
  have eq := inv (descend x) i
  change h i (descend x) + remField a (cut χ h) i (d.pos (descend x)) = f i (q.pos (descend x)) at eq
  rw [dx,qx] at eq
  change χ (descend x)*h i (descend x) + remField a (cut χ h) i x = f i x
  rwa [cx,one_mul]

theorem on_balls {G : E → W} {x₀ : E} {b ρ : ℝ} (a : Blocks G x₀ b) (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ t > 0, t ≤ min b ρ ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ f : Fin 4 → E → ℝ,
      (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (Metric.ball x₀ b)) ∧
        (∀ x ∈ Metric.ball x₀ t, ∀ i, reducedOperator G u x i = f i x) ∧
        ∀ n (B : ℝ), 0 ≤ B → (∀ i, JetsOn (Metric.ball x₀ ρ) (f i) (n+9) B) →
          ∀ i, JetsOn (Metric.ball x₀ b) (u i) n (C n*B) := by 
  obtain ⟨d⟩ := BallChart.exists_chart x₀ hb
  obtain ⟨q⟩ := BallChart.exists_chart x₀ hρ
  obtain ⟨χ,sχ,near,contract⟩ := small_response a d
  obtain ⟨t,ht,sub,works⟩ := fixed_gate hb hρ d q χ sχ near
  exact ⟨t,ht,sub,works a contract⟩

theorem regular_background {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {x₀ : E} (hx : x₀ ∈ Ω)
    (reg : ∀ η ∈ Sphere, gradient (principalCoefficient G x₀,η) ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t > 0, t ≤ ρ ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ f : Fin 4 → E → ℝ,
      (∀ i, ContDiffOn ℝ ord (f i) (Metric.ball x₀ ρ)) →
      ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (Metric.ball x₀ t)) ∧
        (∀ x ∈ Metric.ball x₀ t, ∀ i, reducedOperator G u x i = f i x) ∧
        ∀ n (B : ℝ), 0 ≤ B → (∀ i, JetsOn (Metric.ball x₀ ρ) (f i) (n+9) B) →
          ∀ i, JetsOn (Metric.ball x₀ t) (u i) n (C n*B) := by
  obtain ⟨b,hb,all⟩ := on_regular_set op hg piv hx (isCompact_sphere (0:E) 1) reg
  let a : Blocks G x₀ b := fun j => (all (unitVector j)).some
  obtain ⟨t,ht,sub,C,nn,solve⟩ := on_balls a hb hρ
  have incl := Metric.ball_subset_ball (x := x₀) (sub.trans (min_le_left _ _))
  refine ⟨t,ht,sub.trans (min_le_right _ _),C,nn,?_⟩
  intro f sf
  obtain ⟨u,su,phys,bound⟩ := solve f sf
  exact ⟨u,fun i => (su i).mono incl,phys,fun n B hB jets i m hm x hx => bound n B hB jets i m hm x (incl hx)⟩

end
end Conformal49.FixedInverseBounds
