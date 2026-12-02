import Schlafli.ChosenOrbitGuard
import Schlafli.SeeleyFrechetSup
import Schlafli.MetricDiagonalScales
import Schlafli.PolynomialLossRealization

namespace Schlafli.ChosenMetricTerminal
open Set Filter ParameterVariation ThreePolynomialSeed ThreeParameterMap NewtonRealization
open ConcreteNewtonStage ChosenOrbitSolver MovingMetricIdentity
open NewtonTorusSmoothing NewtonFourierTail MetricSeedEnergy MetricSeedStartup MetricInitialization
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 750

def magnitude (v : Data) (k : ℕ := 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,normAt k (SeeleyNewtonTorus.extendData v i j)

theorem nonneg (v : Data) (k : ℕ := 3) : 0≤magnitude v k :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))

theorem entry_le (v : Data) (i j : Fin 3) (k : ℕ := 3) : normAt k (SeeleyNewtonTorus.extendData v i j)≤magnitude v k :=
  (Finset.single_le_sum (f:=fun l : Fin 3 => normAt k (SeeleyNewtonTorus.extendData v i l))
    (fun k _ => Real.sqrt_nonneg _) (Finset.mem_univ j)).trans
  (Finset.single_le_sum (f:=fun l : Fin 3 => ∑ j : Fin 3, normAt k (SeeleyNewtonTorus.extendData v l j))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Finset.mem_univ i))

def error (g : Metric) (r s : ℝ) (θ : ℕ→ℝ) (solver : State→Data→Raw) (n : ℕ) (k : ℕ := 3) :=
  magnitude (entries g r s (orbit g r s θ solver ChosenOrbitSolver.seed n)) k

theorem seed_entries (g : Metric) (r s : ℝ) (i j : Fin 3) :
    entries g r s ChosenOrbitSolver.seed i j=errorEntry g s r i j := by
  funext x
  change defect g r s ChosenOrbitSolver.seed x (basis i) (basis j)=_
  rw [defect_apply]
  have a : metric g (r • x) (basis i) (basis j)=g (r • x) i j := by
    classical simp [metric,basis,Matrix.one_apply]
  have b : ThreePolynomialSeed.dot (basis i) (basis j)=(1:M3) i j := by
    fin_cases i <;> fin_cases j <;> norm_num [ThreePolynomialSeed.dot,basis,Matrix.one_apply,Fin.ext_iff]
  rw [a,b]; rfl

/-- The nine-term Sobolev error of the actual extended seed defect can be made
small after the entire cutoff scale, loss and common estimates have been fixed. -/
theorem startup {Ω D : Set Vec} {g : Metric} {S R : ℝ}
    (F : MetricDiagonalScales.Family Ω D g S R) (o : IsOpen Ω)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (domain : SeeleyNewtonTorus.solveBall⊆D)
    (T : ℝ) (ht : 0<T) (J : ℕ) {δ : ℝ} (hδ : 0<δ) (k : ℕ := 3) :
    ∀ᶠ n : ℕ in atTop, F.s n<δ ∧ T^(4*J+16)*magnitude (entries g (F.r n) (F.s n) ChosenOrbitSolver.seed) k≤1 := by
  obtain ⟨C,hC,bound⟩ := SeeleyNewtonTorus.fixedDataFrechetSup k
  let b := 1/(9*(C+1)*T^(4*J+16))
  have hb : 0<b := by dsimp [b]; positivity
  have smallS : ∀ᶠ n : ℕ in atTop, F.s n<δ := by
    have tend : ∀ᶠ n : ℕ in atTop, MetricDiagonalScales.step n<δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)
    filter_upwards [tend] with n hn; exact ((F.hs n).2.trans_le (min_le_right _ _)).trans hn
  filter_upwards [smallS,F.residual_small o hg k hb] with n sn hj
  refine ⟨sn,?_⟩
  let v := entries g (F.r n) (F.s n) ChosenOrbitSolver.seed
  have inside : SeeleyNewtonTorus.solveBall ⊆ (fun x : Vec => F.r n • x) ⁻¹' Ω := fun x hx => F.maps n x (domain hx)
  have hs (i j) : ContDiffOn ℝ ∞ (fun x : Vec => g (F.r n • x) i j) SeeleyNewtonTorus.solveBall :=
    (hg i j).comp (contDiff_const.smul contDiff_id).contDiffOn inside
  have bd (i j) : normAt k (SeeleyNewtonTorus.extendData v i j)≤C*b := by
    apply bound v i j b hb.le (ChosenOrbitSolver.entries_smooth hs cubic_smooth normal_smooth FourierStageGeometry.scalar_smooth i j)
    intro l hl x hx
    have box : x∈SeeleyNewtonTorus.solveBall := SeedFourierBallInverse.contains_box (by norm_num : (1:ℝ)/128<1/100) hx
    dsimp only [v]; rw [seed_entries]; exact (hj x (domain box) i j l hl).le
  have sum : magnitude v k≤9*(C*b) :=
    (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => bd i j))).trans_eq (by simp; ring)
  apply (mul_le_mul_of_nonneg_left sum (pow_nonneg ht.le _)).trans
  dsimp [b]
  have powPos := pow_pos ht (4*J+16)
  rw [show 9*(C*(1/(9*(C+1)*T^(4*J+16)))) = C/((C+1)*T^(4*J+16)) by field_simp;ring]
  rw [mul_div_assoc',div_le_iff₀ (mul_pos (by linarith) powPos)]
  nlinarith

def orbitRaw {Ω D : Set Vec} {g : Metric} {S R : ℝ} (F : MetricDiagonalScales.Family Ω D g S R)
    (M G H : ℝ) (ℓ : ℕ) (T : ℝ) :=
  rawStep g (F.r ℓ) (F.s ℓ) (NewtonGuard.cutoff T) (ChosenStageSolver.solve M G H (F.s ℓ)) ChosenOrbitSolver.seed

def orbitError {Ω D : Set Vec} {g : Metric} {S R : ℝ} (F : MetricDiagonalScales.Family Ω D g S R)
    (M G H : ℝ) (ℓ : ℕ) (T : ℝ) (k : ℕ := 3) :=
  fun n => error g (F.r ℓ) (F.s ℓ) (NewtonGuard.cutoff T) (ChosenStageSolver.solve M G H (F.s ℓ)) n k

/-- The two numerical estimates for the very same selected raw correction
and the nine-channel Sobolev defect. Constants are uniform over shrinking
metric scales and initial cutoffs. -/
structure UniformEstimates {Ω D₀ : Set Vec} {g : Metric} {S R : ℝ} (F : MetricDiagonalScales.Family Ω D₀ g S R)
    (η M G H : ℝ) (k : ℕ := 3) where
  q : ℕ
  C : ℝ
  A : ℝ
  E : ℕ→ℝ
  D : ℕ→ℝ
  nnC : 0≤C
  nnA : 0≤A
  nnE : ∀ m, 0≤E m
  nnD : ∀ m, 0≤D m
  recurrence : ∀ ℓ T, 4≤T → F.s ℓ<η → ∀ m n,
    let θ := NewtonGuard.cutoff T
    let v := orbitRaw F M G H ℓ T
    let e := orbitError F M G H ℓ T k
    ChosenOrbitGuard.guard θ v n<η → e (n+1) ≤ C*θ n^(2*q)*e n^2+E m/θ n^m
  updates : ∀ ℓ T, 4≤T → F.s ℓ<η → ∀ m n,
    let θ := NewtonGuard.cutoff T
    let v := orbitRaw F M G H ℓ T
    let e := orbitError F M G H ℓ T k
    ChosenOrbitGuard.guard θ v n<η → spectralBound (θ n) (v n) (A*θ n^q*e n+D m/θ n^m)

private theorem seed_bounded : ∃ B:ℝ, 0≤B ∧ ∀ x∈SeedBallTrace.smallBall,
    ‖fderiv ℝ cubic x‖≤B ∧ |FourierStageGeometry.scalarSeed x|≤B := by
  let D := Metric.closedBall (0:Vec) 1
  have compact : IsCompact D := isCompact_closedBall _ _
  have sc := FourierStageGeometry.scalar_smooth.continuous
  obtain ⟨P,hP⟩ := compact.exists_bound_of_continuousOn ((cubic_smooth (n:=∞)).fderiv_right (m:=∞) (by simp)).continuous.continuousOn
  obtain ⟨Q,hQ⟩ := compact.exists_bound_of_continuousOn sc.continuousOn
  refine ⟨max 0 (max P Q),le_max_left _ _,?_⟩
  intro x hx
  have d : x∈D := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1:ℝ)/128≤1) hx)
  exact ⟨(hP x d).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (by simpa only [Real.norm_eq_abs] using hQ x d : |FourierStageGeometry.scalarSeed x|≤Q).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- End-to-end reduction for a normalized original metric: the two actual
estimates choose a cutoff first, then a single admissible member of the
pre-existing shrinking family, and deliver the smooth finite construction. -/
theorem realizeAt {k : ℕ} (hk : 3≤k) {Ω D₀ : Set Vec} {g : Metric} {S R η M G H : ℝ}
    (F : MetricDiagonalScales.Family Ω D₀ g S R) (o : IsOpen Ω)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω) (box : SeeleyNewtonTorus.solveBall⊆D₀)
    (hη : 0<η) (U : UniformEstimates F η M G H k) : Nonempty (FiniteConstruction Ω g) := by
  let J := U.q+10
  let a := 6*ChosenOrbitGuard.K*U.A
  let b := 6*ChosenOrbitGuard.K*U.D 26
  have ha : 0≤a := mul_nonneg (mul_nonneg (by norm_num) ChosenOrbitGuard.nonneg_K) U.nnA
  have hb : 0≤b := mul_nonneg (mul_nonneg (by norm_num) ChosenOrbitGuard.nonneg_K) (U.nnD 26)
  let T := NewtonGuard.firstCutoff U.C (U.E (28+6*J)) (a+b) η
  obtain ⟨hT,hsz,hbudget⟩ := NewtonGuard.firstCutoff_ok U.C (U.E (28+6*J)) (a+b) η hη
  have hT' : 0<T := by linarith
  let θ := NewtonGuard.cutoff T
  have θ0 : θ 0=T := rfl
  have hθ (n) : 1≤θ n := NewtonGuard.cutoff_ge_one (by linarith : 1≤T) n
  obtain ⟨B,hB,seedB⟩ := seed_bounded
  let L := B+jetBudget T U.A (U.D 14)
  let δ := min η (1/(2*(1+|L|)))
  have hδ : 0<δ := lt_min hη (by positivity)
  obtain ⟨ℓ,hs,small⟩ := (startup F o hg box T hT' J hδ k).exists
  have s0 := (F.hs ℓ).1
  have r0 := (F.hr ℓ).1
  have sη := hs.trans_le (min_le_left _ _)
  have sl : F.s ℓ*L ≤ 1/2 := by
    have frac := hs.trans_le (min_le_right _ _)
    have hpos : 0 < 2*(1+|L|) := by positivity
    have mul := (lt_div_iff₀ hpos).mp frac
    calc
      F.s ℓ*L ≤ F.s ℓ*(1+|L|) := mul_le_mul_of_nonneg_left (by linarith only [le_abs_self L]) s0.le
      _ = F.s ℓ*(2*(1+|L|))/2 := by ring
      _ ≤ 1/2 := div_le_div_of_nonneg_right mul.le (by norm_num)
  let solver := ChosenStageSolver.solve M G H (F.s ℓ)
  let v := orbitRaw F M G H ℓ T
  let e := orbitError F M G H ℓ T k
  let z := orbit g (F.r ℓ) (F.s ℓ) θ solver ChosenOrbitSolver.seed
  have scaled (i j) : ContDiffOn ℝ ∞ (fun x : Vec => g (F.r ℓ • x) i j) SeeleyNewtonTorus.solveBall :=
    (hg i j).comp (contDiff_const.smul contDiff_id).contDiffOn (fun x hx => F.maps ℓ x (box hx))
  have smooth_data (n i j) : ContDiffOn ℝ ∞ (entries g (F.r ℓ) (F.s ℓ) (z n) i j) SeeleyNewtonTorus.solveBall := by
    obtain ⟨su,sv,sw⟩ := ChosenOrbitSolver.state_smooth g (F.r ℓ) (F.s ℓ) θ solver n
    exact ChosenOrbitSolver.entries_smooth scaled su sv sw i j
  have sstep (n) : θ (n+1) = θ n^(3/2:ℝ) := rfl
  have inclusion : ∀ x∈SeedBallTrace.smallBall,F.r ℓ • x∈Ω :=
    fun x hx => F.maps ℓ x (box (Metric.ball_subset_ball (by norm_num : (1:ℝ)/128≤1/100) hx))
  refine ⟨realize_polynomial_loss g SeedBallTrace.smallBall Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self (by norm_num))
    r0 s0 inclusion ChosenOrbitSolver.seed cubic_smooth normal_smooth FourierStageGeometry.scalar_smooth solver θ e
    (ChosenOrbitGuard.guard θ v) U.q (U.q+10) J U.C a b η U.E (by dsimp [J]; omega)
    (by dsimp [J];omega) hT hθ sstep (fun n => nonneg _ k) U.nnC ha hb U.nnE hη (ChosenOrbitGuard.guard_zero θ v).le
    small hsz hbudget (U.recurrence ℓ T hT sη) ?_ SeeleyNewtonTorus.extendData ?_ (j:=k) hk ?_ ?_
    U.A U.D U.nnA U.nnD (U.updates ℓ T hT sη) B seedB sl⟩
  · intro n hg'
    exact ChosenOrbitGuard.move U.q θ v n (zero_lt_one.trans_le (hθ n)) U.A (U.D 26) (e n) (U.updates ℓ T hT sη 26 n hg')
  · intro n vₙ x hx i j
    exact SeeleyNewtonTorus.extendData_agrees _ (fun i j => (smooth_data n i j).continuousOn.mono
      (SeedFourierBallInverse.contains_box (by norm_num : (1:ℝ)/128<1/100))) x hx i j
  · intro n i j
    exact SeedFourierBallInverse.source_energy _ (by norm_num : (1:ℝ)/128<1/100) (smooth_data n) i j k
  · intro n _ i j
    exact entry_le _ i j k

theorem realize {Ω D₀ : Set Vec} {g : Metric} {S R η M G H : ℝ}
    (F : MetricDiagonalScales.Family Ω D₀ g S R) (o : IsOpen Ω)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω) (box : SeeleyNewtonTorus.solveBall⊆D₀)
    (hη : 0<η) (U : UniformEstimates F η M G H) : Nonempty (FiniteConstruction Ω g) :=
  realizeAt (k:=3) le_rfl F o hg box hη U

/-- Suffices to establish the two explicit uniform inequalities for the
selected solver. All cutoff selection, metric initialization, regularity,
domain, and geometric limiting arguments follow within Lean. -/
theorem conformal_of_uniform_at (k : ℕ) (hk : 3≤k)
    (est : ∀ (Ω : Set Vec) (g : Metric), IsOpen Ω → (0:Vec)∈Ω →
      (∀ i j,ContDiffOn ℝ ∞ (fun x => g x i j) Ω) → (∀ x∈Ω,(g x).PosDef) → g 0=1 →
      ∀ F : MetricDiagonalScales.Family Ω (Metric.closedBall (0:Vec) 1) g 1 1,
        ∃ η M G H : ℝ, 0<η ∧ Nonempty (UniformEstimates F η M G H k)) : Schlafli.LocalConformal35 := by
  apply NewtonRealization.finite_constructions_suffice
  intro Ω g op org hg pd eg
  obtain ⟨F⟩ := MetricDiagonalScales.exists_family op org (isCompact_closedBall (0:Vec) 1) g hg eg zero_lt_one zero_lt_one
  obtain ⟨η,M,G,H,hη,⟨U⟩⟩ := est Ω g op org hg pd eg F
  exact realizeAt hk F op hg (fun _ hx => Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by norm_num : (1:ℝ)/100≤1) hx)) hη U

theorem conformal_of_uniform
    (est : ∀ (Ω : Set Vec) (g : Metric), IsOpen Ω → (0:Vec)∈Ω →
      (∀ i j,ContDiffOn ℝ ∞ (fun x => g x i j) Ω) → (∀ x∈Ω,(g x).PosDef) → g 0=1 →
      ∀ F : MetricDiagonalScales.Family Ω (Metric.closedBall (0:Vec) 1) g 1 1,
        ∃ η M G H : ℝ, 0<η ∧ Nonempty (UniformEstimates F η M G H)) : Schlafli.LocalConformal35 :=
  conformal_of_uniform_at 3 le_rfl est

#print axioms conformal_of_uniform_at
#print axioms realizeAt
#print axioms conformal_of_uniform
#print axioms realize
#print axioms startup
end
end Schlafli.ChosenMetricTerminal
