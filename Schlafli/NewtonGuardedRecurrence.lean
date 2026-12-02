import Schlafli.NewtonGuardedOrbitIndex
import Schlafli.PhysicalNewtonResidualExtension
import Schlafli.NewtonCorrectionJets
import Schlafli.NewtonRetainedSize
import Schlafli.ChosenMetricTerminal

namespace Schlafli.NewtonGuardedRecurrence
open Set ParameterVariation ConcreteNewtonStage PhysicalNewtonResidual NewtonStageCoefficientGrowth
open MetricDiagonalScales NewtonGuardedOrbitFamily NewtonTorusSmoothing NewtonFourierTail
open FourierRawJetBounds FourierSeedBackground
open scoped ContDiff
noncomputable section
set_option maxRecDepth 1000
set_option maxHeartbeats 1100000

variable {Ω : Set T} {g : ConcreteNewtonStage.Metric} {S R : ℝ} {F : Family Ω input g S R}
    {ρ M G H : ℝ}

abbrev raw (i : Index F ρ M G H) := steps F M G H i.m i.θ i.n
def error6 (i : Index F ρ M G H) := errorNorm 6 i.data
def nextError (i : Index F ρ M G H) :=
  errorNorm 6 (entries g (F.r i.m) (F.s i.m) (orbitAt F M G H i.m i.θ (i.n+1)))

private def channel : Component → ThreeMovingPencil.Six
  | .inl i => .inl i
  | .inr (.inl i) => .inr i.castSucc
  | .inr (.inr _) => .inr 2
private theorem channel_eq (v : Raw) (q : Component) :
    rawComponent v q = ChosenOrbitGuard.entry v (channel q) := by
  rcases q with i|(i|i)
  · rfl
  · fin_cases i <;> rfl
  · rfl

theorem seed_regular : Regular ChosenOrbitSolver.seed :=
  ⟨ThreeParameterMap.cubic_smooth,ThreeParameterMap.normal_smooth,FourierStageGeometry.scalar_smooth⟩

private theorem component_regular {z : State} (h : Regular z) (q : Component) :
    ContDiff ℝ ∞ (component z q) := by
  rcases q with i|(i|i)
  · exact (contDiff_apply ℝ ℝ i).comp h.u
  · exact (contDiff_apply ℝ ℝ i).comp h.v
  · exact h.w

private theorem seed_upper :
    ∃ C : ℝ, 0≤C ∧ ∀ (q : Component) (k : ℕ), k≤7 → ∀ x∈SeeleyNewtonTorus.core,
      ‖iteratedFDeriv ℝ k (component ChosenOrbitSolver.seed q) x‖ ≤ C := by
  let K := Metric.closedBall (0:T) 1
  have compact : IsCompact K := isCompact_closedBall _ _
  have ex (q : Component) (k : Fin 8) := compact.exists_bound_of_continuousOn
    ((component_regular seed_regular q).continuous_iteratedFDeriv (m:=(k:ℕ)) (finite_le _)).continuousOn
  choose C c using ex
  let B := ∑ q : Component, ∑ k : Fin 8, max 0 (C q k)
  have n (q : Component) (k : Fin 8) : 0≤max 0 (C q k) := le_max_left _ _
  refine ⟨B,Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun k _ => n p k)),?_⟩
  intro q k hk x hx
  let l : Fin 8 := ⟨k,by omega⟩
  have inside : x ∈ K := Metric.ball_subset_closedBall (Metric.ball_subset_ball
    (by norm_num : (1/128:ℝ)≤1) hx)
  refine (c q l x inside).trans ((le_max_right 0 (C q l)).trans ?_)
  apply (Finset.single_le_sum (f:=fun k => max 0 (C q k)) (fun k _ => n q k) (Finset.mem_univ l)).trans
  exact Finset.single_le_sum (f:=fun p => ∑ k : Fin 8,max 0 (C p k))
    (fun p _ => Finset.sum_nonneg (fun k _ => n p k)) (Finset.mem_univ q)

/-- The H¹⁰ cumulative guard gives a genuinely fixed C⁷ background on
every admitted open cube, including the seed and the initial stage. -/
theorem background (hρ : 0≤ρ) : ∃ B : ℝ, 0≤B ∧ ∀ (i : Index F ρ M G H) (h : Regular i.z),
    ∀ x ∈ SeeleyNewtonTorus.core, boundedState 6 x i.z h B := by
  obtain ⟨C,hC,c⟩ := seed_upper
  refine ⟨jetFactor 6*(C+ρ),mul_nonneg (mul_nonneg (zero_le_one.trans (NewtonPointJetGauge.positive 6))
    (by norm_num)) (add_nonneg hC hρ),?_⟩
  intro i h x hx
  let v := steps F M G H i.m i.θ
  have bd (q : Component) (l : ℕ) (hl : l≤7) :
      ‖iteratedFDeriv ℝ l (component i.z q) x‖ ≤ C+ρ := by
    let f : ℕ → Fin 1 → Field := fun j _ => rawComponent (v j) q
    have bound : ∑ j∈Finset.range i.n, multiplier 7*normAt 10 (smooth (i.θ j) (f j 0)) ≤ρ := by
      simpa only [f,channel_eq] using (ChosenOrbitGuard.component_le i.θ v i.n (channel q)).trans i.guard.le
    let V := fun y => series (Finset.range i.n) i.θ f y 0
    have reg : Bound 7 ρ V := series_bound _ i.θ (fun j _ => i.one j) f 0 bound
    have eq : component i.z q = component ChosenOrbitSolver.seed q + V := by
      rw [Index.z,orbitAt,orbitComponent]
      rfl
    have hv : ContDiff ℝ (l:ℕ) V := reg.smooth.of_le (finite_le _)
    have hs : ContDiff ℝ (l:ℕ) (component ChosenOrbitSolver.seed q) :=
      (component_regular seed_regular q).of_le (finite_le _)
    rw [eq,iteratedFDeriv_add_apply hs.contDiffAt hv.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add (c q l hl x hx) (reg.size l hl x))
  exact bounded_of_components _ _ _ _ _
    (fun l hl => bd (.inr (.inr ())) l (by omega))
    (fun l hl p => bd (.inl p) (l+1) (by omega))
    (fun l hl p => bd (.inr (.inl p)) (l+1) (by omega))

theorem regular_raw (i : Index F ρ M G H)
    (go : ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data) (q : Component) (j : ℕ) :
    Summable (mass j (coeff (rawComponent (raw i) q))) := by
  obtain ⟨b,hb⟩ := go
  change Summable (mass j (coeff (rawComponent (ChosenStageSolver.solve M G H (F.s i.m) i.z i.data) q)))
  rw [hb]
  rcases q with l|(l|l)
  · exact ChosenStageSolver.coordinate_energy b (.inl l) j
  · exact ChosenStageSolver.coordinate_energy b (.inr l.castSucc) j
  · exact ChosenStageSolver.coordinate_energy b (.inr 2) j

private theorem prev_le (i : Index F ρ M G H) : i.prev ≤ i.T := by
  have ht : (0:ℝ) ≤ i.θ i.n := zero_le_one.trans (i.one i.n)
  have hp := i.prev_one
  by_contra! neg
  have sq := pow_lt_pow_left₀ neg ht (by decide : 2≠0)
  have ge := pow_le_pow_right₀ hp (by decide : 2≤3)
  linarith only [i.link,sq,ge]

/-- Uniform recurrence for the actual selected raw correction on every
guarded metric/index pair. H⁶ on the datum and the fixed H¹⁰ background
give exactly the seven original-coordinate derivatives used in the step. -/
theorem indexed (hρ : 0≤ρ) (hsmall : ρ≤1) (hg : ∀ p q, ContDiffOn ℝ ∞ (fun x => g x p q) Ω)
    (go : ∀ i : Index F ρ M G H, ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data)
    (a : ℕ)
    (high : ∀ j, ∃ C : ℝ, 0≤C ∧ ∀ (i : Index F ρ M G H) q,
      normAt j (rawComponent (raw i) q) ≤ C*i.prev^(j+a))
    (A : ℝ) (hA : 0≤A) (low : ∀ (i : Index F ρ M G H) q,
      normAt 0 (rawComponent (raw i) q) ≤ A*error6 i) :
    ∃ B : ℝ, 0≤B ∧ ∀ m : ℕ, ∃ Z : ℝ, 0≤Z ∧ ∀ i : Index F ρ M G H,
      nextError i ≤ B*i.T^(2*(10+(10+a)))*(error6 i)^2+Z/i.T^m := by
  obtain ⟨Mb,hm,bg⟩ := background (F:=F) (M:=M) (G:=G) (H:=H) hρ
  obtain ⟨C,hc,b0⟩ := high 0
  have reg := fun (i : Index F ρ M G H) => regular_raw i (go i)
  have tails (m : ℕ) := NewtonCorrectionJets.discarded (fun i : Index F ρ M G H => i.T)
    (fun i => i.prev) raw a 6 m (fun i => i.one i.n) (fun i => zero_le_one.trans i.prev_one)
    (fun i => i.link) reg high
  choose E he te using tails
  let J := NewtonRetainedSize.coefficient 6
  have jp : 0≤J := NewtonRetainedSize.positive _
  obtain ⟨B,hB,run⟩ := uniform_step 6 10 (10+a) Mb (J*C) (J*A) hm
    (mul_nonneg jp hc) (mul_nonneg jp hA) E (fun _ => 0) he (fun _ => le_rfl)
  refine ⟨B,hB,fun m => ?_⟩
  obtain ⟨Z,hZ,ind⟩ := run m
  refine ⟨Z,hZ,fun i => ?_⟩
  let h := orbit_regular g (F.r i.m) (F.s i.m) i.θ (solver (F.s i.m) M G H)
    ChosenOrbitSolver.seed seed_regular i.n
  have sm (p q) : ContDiffOn ℝ ∞ (fun x : T => g (F.r i.m • x) p q) SeeleyNewtonTorus.solveBall :=
    (hg p q).comp (contDiff_const_smul _).contDiffOn (fun x hx => F.maps i.m x
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1/100:ℝ)≤1) hx)))
  have issue := issued_actual g (F.r i.m) (F.s i.m) M G H i.z h sm (go i)
  apply ind g (F.r i.m) (F.s i.m) (i.hs.trans hsmall) i.θ (solver (F.s i.m) M G H)
    ChosenOrbitSolver.seed seed_regular sm i.n (i.one i.n) issue.1 issue.2 (bg i h)
  · intro x _
    exact NewtonRetainedSize.size_cap 6 a i.T i.prev (i.one i.n) (zero_le_one.trans i.prev_one)
      (prev_le i) (raw i) C hc (fun q => reg i q 0) (fun q => by simpa using b0 i q) x
  · intro x _
    simpa only [zero_div,add_zero] using NewtonRetainedSize.size_small 6 i.T (error6 i) (i.one i.n)
      (errorNorm_nonneg 6 i.data) (raw i) A hA (fun q => reg i q 0) (low i) x
  · intro x _
    exact te m i _ x

private def from_cut (ℓ : ℕ) (t : ℝ) (ht : 4≤t) (hs : F.s ℓ<ρ) (n : ℕ)
    (good : ChosenOrbitGuard.guard (NewtonGuard.cutoff t)
      (ChosenMetricTerminal.orbitRaw F M G H ℓ t) n<ρ) : Index F ρ M G H where
  m := ℓ
  θ := NewtonGuard.cutoff t
  mono := by
    apply monotone_nat_of_le_succ
    intro j
    have one := NewtonGuard.cutoff_ge_one (show 1≤t by linarith) j
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤3/2)
  one := NewtonGuard.cutoff_ge_one (by linarith)
  next := fun j => (previous_properties t (by linarith) (j+1)).2.1
  n := n
  hs := by rw [abs_of_pos (F.hs ℓ).1]; exact hs.le
  guard := good

/-- Exactly the two fields of the existing terminal object, at grade six.
Its polynomial raw-update estimate is deduced from plain H⁰ contraction.
The resulting object is a term of the final geometric construction. -/
theorem terminal (hρ : 0≤ρ) (hsmall : ρ≤1) (hg : ∀ p q, ContDiffOn ℝ ∞ (fun x => g x p q) Ω)
    (go : ∀ i : Index F ρ M G H, ChosenStageSolver.Issued M G H (F.s i.m) i.z i.data)
    (a : ℕ)
    (high : ∀ j, ∃ C : ℝ, 0≤C ∧ ∀ (i : Index F ρ M G H) q,
      normAt j (rawComponent (raw i) q) ≤ C*i.prev^(j+a))
    (A : ℝ) (hA : 0≤A) (low : ∀ (i : Index F ρ M G H) q,
      normAt 0 (rawComponent (raw i) q) ≤ A*error6 i) :
    Nonempty (ChosenMetricTerminal.UniformEstimates F ρ M G H 6) := by
  obtain ⟨B,hB,next⟩ := indexed hρ hsmall hg go a high A hA low
  choose Z hZ estimate using next
  refine ⟨{
    q := 10+(10+a), C := B, A := A, E := Z, D := fun _ => 0
    nnC := hB, nnA := hA, nnE := hZ, nnD := fun _ => le_rfl
    recurrence := ?_, updates := ?_ }⟩
  · intro ℓ t ht hs m n
    dsimp only
    intro good
    exact estimate m (from_cut ℓ t ht hs n good)
  · intro ℓ t ht hs m n
    dsimp only
    intro good
    let i : Index F ρ M G H := from_cut ℓ t ht hs n good
    have e0 : 0≤error6 i := errorNorm_nonneg _ _
    have tt : (1:ℝ) ≤ i.θ i.n := i.one i.n
    have bd (q : Component) : normAt 0 (smooth i.T (rawComponent (raw i) q)) ≤
        A*i.T^(10+(10+a))*error6 i+0/i.T^m := by
      let f := rawComponent (raw i) q
      have rf := regular_raw i (go i) q 0
      have contract := (smoothing_bounds i.T (zero_lt_one.trans_le tt) 0 0 f rf rf).1
      simp only [Nat.add_zero,pow_zero,one_mul] at contract
      simp only [zero_div,add_zero]
      exact contract.trans ((low i q).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hA (one_le_pow₀ tt)) e0))
    exact ⟨fun k => bd (.inl k),fun k => bd (.inr (.inl k)),bd (.inr (.inr ()))⟩

#print axioms indexed
#print axioms terminal
#print axioms background
end
end Schlafli.NewtonGuardedRecurrence
