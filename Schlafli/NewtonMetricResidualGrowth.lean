import Schlafli.MetricDiagonalScales
import Schlafli.NewtonStageCoefficientGrowth
import Schlafli.SeeleyFrechetSup

namespace Schlafli.NewtonMetricResidualGrowth
open NewtonStageCoefficientGrowth MetricDiagonalScales MetricSeedStartup MetricInitialization ThreeMovingPencil
open ThreeParameterMap ThreePolynomialSeed ConcreteNewtonStage MovingMetricIdentity
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000

def geometry (p q : Fin 3) (z : Bundle) : ℝ :=
  ParameterBlowup.reduced z.1.1 z.2 (basis p) (basis q)
    (z.1.2.1 0 p) (z.1.2.1 0 q) (z.1.2.1 1 p 0) (z.1.2.1 1 p 1) (z.1.2.1 1 q 0) (z.1.2.1 1 q 1)

theorem geometry_smooth (p q : Fin 3) : ContDiff ℝ ∞ (geometry p q) := by
  unfold geometry ParameterBlowup.reduced ThreePolynomialSeed.dot
  have entry (a : Fin 2) (b c : Fin 3) : ContDiff ℝ ∞ (fun z : Bundle => z.1.2.1 a b c) :=
    (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp (contDiff_snd.fst.comp contDiff_fst)))
  repeat' first | exact entry _ _ _ | exact contDiff_const | exact contDiff_snd | exact contDiff_fst.fst |
    apply ContDiff.add | apply ContDiff.mul

def SampleState {η : ℝ} (i : Sample η) : State :=
  (cubic+reading i.θ i.u i.n,seedNormal+reading i.θ i.v i.n,
    fun x => quad ThreeReferenceData.schouten x+reading i.θ i.w i.n x 0)

theorem geometric_identity {η : ℝ} (i : Sample η) (x : Vec) (p q : Fin 3) :
    reducedMap i.s (SampleState i).1 (SampleState i).2.1 (SampleState i).2.2 x (basis p) (basis q) =
      geometry p q (i.Z x) := rfl

private theorem eval_metric (g : ConcreteNewtonStage.Metric) (x : Vec) (p q : Fin 3) :
    NewtonRealization.metric g x (basis p) (basis q) = g x p q := by
  classical simp [NewtonRealization.metric,basis,Matrix.one_apply]
private theorem eval_flat (p q : Fin 3) : ThreePolynomialSeed.dot (basis p) (basis q)=(1:M3) p q := by
  fin_cases p <;> fin_cases q <;> norm_num [ThreePolynomialSeed.dot,basis,Matrix.one_apply,Fin.ext_iff]

theorem entries_eq {Ω : Set Vec} {S R : ℝ} {g : Vec→M3}
    (F : Family Ω input g S R) {η : ℝ} (m : ℕ) (i : Sample η) (s_eq : i.s=F.s m) (p q : Fin 3) :
    entries g (F.r m) i.s (SampleState i) p q =
      target g (F.s m) (F.r m) p q - (geometry p q ∘ i.Z) := by
  funext x
  unfold entries
  rw [defect_apply,geometric_identity,eval_metric,eval_flat,s_eq]
  rfl

private theorem solve_inside : SeeleyNewtonTorus.solveBall⊆input :=
  (Metric.ball_subset_ball (by norm_num : (1:ℝ)/100 ≤ 1)).trans Metric.ball_subset_closedBall

private theorem cube_inside : SeeleyNewtonTorus.domain⊆input := by
  intro x hx
  rw [input,Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  rw [Real.norm_eq_abs]; apply abs_le.mpr
  exact ⟨by linarith [(hx k).1],by linarith [(hx k).2]⟩

def residual {Ω : Set Vec} {S R : ℝ} {g : Vec→M3} (F : Family Ω input g S R) {η : ℝ} (m : ℕ) (i : Sample η) :=
  entries g (F.r m) i.s (SampleState i)

/-- Matrix entries of the original metric defect. All geometric sample
indices and all diagonal metric indices share the constants at each order. -/
theorem growth :
    ∃ η : ℝ, 0<η ∧ ∀ {Ω : Set Vec} {g : Vec→M3} {S R : ℝ}, IsOpen Ω →
      (∀ p q,ContDiffOn ℝ InfOrder (fun x => g x p q) Ω) → ∀ F : Family Ω input g S R,
    (∀ (m : ℕ) (i : Sample η), i.s=F.s m → ∀ p q, ContDiffOn ℝ ∞ (residual F m i p q) SeeleyNewtonTorus.solveBall) ∧
    (∀ j : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ (m : ℕ) (i : Sample η), i.s=F.s m → ∀ p q x, x∈input →
      ‖iteratedFDeriv ℝ j (residual F m i p q) x‖≤A*i.scale^j) ∧
    ∀ j : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ (m : ℕ) (i : Sample η), i.s=F.s m → ∀ p q,
      NewtonTorusSmoothing.normAt (3+j) (SeeleyNewtonTorus.extendData (residual F m i) p q) ≤ A*i.scale^(j+3) := by
  obtain ⟨η,hη,K,comp,incl,sm,into,grow⟩ := uniform_raw
  have ht (i : Sample η) : 0 ≤ i.scale := zero_le_one.trans (i.ht i.n)
  have geo (p q : Fin 3) := NewtonGuardedComposition.composition Sample.scale ht Sample.Z input K
    NewtonStageCoefficientGrowth.domain comp domain_open incl (geometry p q) (geometry_smooth p q).contDiffOn sm into grow
  refine ⟨η,hη,?_⟩
  intro Ω g S R op hg F
  have compact : IsCompact input := isCompact_closedBall _ _
  have localS (m : ℕ) (i : Sample η) (s_eq : i.s=F.s m) (p q : Fin 3) :
      ContDiffOn ℝ ∞ (residual F m i p q) SeeleyNewtonTorus.solveBall := by
    rw [residual,entries_eq F m i s_eq p q]
    exact ((F.target_smooth hg m p q).mono (fun x hx => F.maps m x (solve_inside hx))).sub
      ((geometry_smooth p q).comp (sm i)).contDiffOn
  have physical (j : ℕ) : ∃ A : ℝ, 0≤A ∧ ∀ (m : ℕ) (i : Sample η), i.s=F.s m → ∀ p q x, x∈input →
      ‖iteratedFDeriv ℝ j (residual F m i p q) x‖≤A*i.scale^j := by
    obtain ⟨C,hC,metric⟩ := F.uniform op compact hg j
    choose B hB ge using fun z : Fin 3 × Fin 3 => geo z.1 z.2 j
    let L := ∑ z : Fin 3 × Fin 3, B z
    have hL : 0≤L := Finset.sum_nonneg fun z _ => hB z
    refine ⟨C+L,add_nonneg hC hL,?_⟩
    intro m i s_eq p q x hx
    let f := target g (F.s m) (F.r m) p q
    let b := geometry p q ∘ i.Z
    have ed := entries_eq F m i s_eq p q
    have eq : residual F m i p q=f+(-1:ℝ) • b := by rw [residual,ed]; ext; simp [f,b,sub_eq_add_neg]
    have mf := ((F.target_smooth hg m p q).contDiffAt ((F.chart_open op m).mem_nhds (F.maps m x hx))).of_le (show (j : WithTop ℕ∞) ≤ InfOrder from WithTop.coe_le_coe.mpr le_top)
    have bg := ((geometry_smooth p q).comp (sm i)).contDiffAt (x:=x) |>.of_le
      (show (j : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    rw [eq,iteratedFDeriv_add_apply (f:=f) (g:=(-1:ℝ) • b) mf (bg.const_smul (-1:ℝ)),iteratedFDeriv_const_smul_apply bg,add_mul]
    apply (norm_add_le _ _).trans
    simp only [neg_one_smul,norm_neg]
    have bL : B (p,q)≤L := Finset.single_le_sum (fun z _ => hB z) (Finset.mem_univ (p,q))
    exact add_le_add ((metric m p q x hx).1.trans (le_mul_of_one_le_right hC (one_le_pow₀ (i.ht i.n))))
      ((ge (p,q) i x hx).trans (mul_le_mul_of_nonneg_right bL (pow_nonneg (ht i) _)))
  refine ⟨localS,physical,?_⟩
  intro j
  obtain ⟨C,hC,ext⟩ := SeeleyNewtonTorus.fixedDataFrechetSup (3+j)
  choose A hA bd using physical
  let B := ∑ k∈Finset.range (3+j+1), A k
  have hB : 0≤B := Finset.sum_nonneg fun k _ => hA k
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro m i s_eq p q
  have ex := ext (residual F m i) p q (B*i.scale^(3+j)) (mul_nonneg hB (pow_nonneg (ht i) _)) (localS _ _ s_eq _ _)
  have goal := ex (fun k hk x hx => (bd k m i s_eq p q x (cube_inside hx)).trans
    (mul_le_mul (Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (by omega : k < 3+j+1)))
      (pow_le_pow_right₀ (i.ht i.n) hk) (pow_nonneg (ht i) _) hB))
  simpa only [Nat.add_comm j 3,mul_assoc] using goal

#print axioms growth
end
end Schlafli.NewtonMetricResidualGrowth
