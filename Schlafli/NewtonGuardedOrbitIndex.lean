import Schlafli.NewtonMetricResidualGrowth
import Schlafli.ChosenOrbitGuard

namespace Schlafli.NewtonGuardedOrbitFamily
open NewtonStageCoefficientGrowth MetricDiagonalScales MetricSeedStartup ConcreteNewtonStage
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds FourierSeedBackground
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Set ThreePolynomialSeed.Vec} {g : ConcreteNewtonStage.Metric} {S R : ℝ}
def solver (s M G H : ℝ) := ChosenStageSolver.solve M G H s
def orbitAt (F : Family Ω input g S R) (M G H : ℝ) (m : ℕ) (θ : ℕ→ℝ) :=
  orbit g (F.r m) (F.s m) θ (solver (F.s m) M G H) ChosenOrbitSolver.seed
def steps (F : Family Ω input g S R) (M G H : ℝ) (m : ℕ) (θ : ℕ→ℝ) :=
  rawStep g (F.r m) (F.s m) θ (solver (F.s m) M G H) ChosenOrbitSolver.seed

/-- All cutoff sequences, scale members and stages with a small current
cumulative guard for this actual chosen solver. -/
structure Index (F : Family Ω input g S R) (ρ M G H : ℝ) where
  m : ℕ
  θ : ℕ→ℝ
  mono : Monotone θ
  one : ∀ n,1≤θ n
  next : ∀ n,(θ (n+1))^2=(θ n)^3
  n : ℕ
  hs : |F.s m|≤ρ
  guard : ChosenOrbitGuard.guard θ (steps F M G H m θ) n<ρ

variable {F : Family Ω input g S R} {ρ M G H : ℝ}
def Index.T (i : Index F ρ M G H) := i.θ i.n
def Index.prev (i : Index F ρ M G H) := match i.n with
  | 0 => (i.θ 0)^(2/3:ℝ)
  | n+1 => i.θ n
def Index.z (i : Index F ρ M G H) := orbitAt F M G H i.m i.θ i.n
def Index.data (i : Index F ρ M G H) := entries g (F.r i.m) (F.s i.m) i.z
def Index.field (i : Index F ρ M G H) (p q : Fin 3) := SeeleyNewtonTorus.extendData i.data p q

theorem Index.prev_one (i : Index F ρ M G H) : 1 ≤ i.prev := by
  unfold Index.prev
  cases i.n with
  | zero => exact Real.one_le_rpow (i.one _) (by norm_num)
  | succ n => exact i.one _
theorem Index.link (i : Index F ρ M G H) : i.T^2=i.prev^3 := by
  unfold Index.T Index.prev
  cases i.n with
  | zero =>
    rw [←Real.rpow_mul_natCast (zero_le_one.trans (i.one 0))]
    norm_num
  | succ n => exact i.next n

private theorem zero_field (t : ℝ) : smooth t (0:Field)=0 := by
  ext x; simp [smooth,coeff,UnitAddTorus.mFourierCoeff,ContinuousMap.sum_apply,ContinuousMap.smul_apply]
private theorem zero_norm : normAt 10 (0:Field)=0 := by
  simp [normAt,sob,mass,coeff,UnitAddTorus.mFourierCoeff]

private theorem zero_sample (s P : ℝ) {η : ℝ} (hη : 0≤η) (hs : |s|≤η) (hP : 1≤P) :
    ∃ a : Sample η, a.s=s ∧ a.scale=P ∧ NewtonMetricResidualGrowth.SampleState a=ChosenOrbitSolver.seed := by
  have nzero {m : ℕ} : Guard (fun _ => P) (fun (_ : ℕ) (_ : Fin m) => (0:Field)) η 0 := by
    intro i; simpa [ambient,zero_field,zero_norm] using hη
  let a : Sample η := ⟨fun _ => P,monotone_const,fun _ => hP,s,hs,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => 0,0,nzero,nzero,nzero⟩
  have val {m : ℕ} (i : Fin m) (x : FourierSeedTube.P) : reading (fun _ => P) (fun (_ : ℕ) (_ : Fin m) => (0:Field)) 0 x i=0 := by
    simp [reading,ambient,zero_field]
  refine ⟨a,rfl,rfl,?_⟩
  apply Prod.ext
  · funext x k; change _ + reading _ _ _ x k=_; rw [val,add_zero]; rfl
  · apply Prod.ext
    · funext x k; change _ + reading _ _ _ x k=_; rw [val,add_zero]; rfl
    · funext x; change _ + reading _ _ _ x 0=_; rw [val,add_zero]; rfl

private theorem successor (i : Index F ρ M G H) {η : ℝ} (hρ : ρ≤η) (n : ℕ) (hn : i.n=n+1) :
    ∃ a : Sample η, a.s=F.s i.m ∧ a.scale=i.θ n ∧ NewtonMetricResidualGrowth.SampleState a=i.z := by
  let f := steps F M G H i.m i.θ
  have small (q : ThreeMovingPencil.Six) : normAt 10 (ambient i.θ (fun j => ChosenOrbitGuard.entry (f j) q) (n+1))≤η := by
    apply (ChosenOrbitGuard.ambient i.θ f (n+1) (i.θ n) (fun j hj => i.mono (by omega)) q).trans
    exact (hn ▸ i.guard).le.trans hρ
  let u : FieldFamily 3 := fun j => (f j).1
  let v : FieldFamily 2 := fun j => (f j).2.1
  let w : FieldFamily 1 := fun j _ => (f j).2.2
  have hu : Guard i.θ u η n := fun k => small (.inl k)
  have hv : Guard i.θ v η n := by intro k; fin_cases k <;> first | exact small (.inr 0) | exact small (.inr 1)
  have hw : Guard i.θ w η n := fun _ => small (.inr 2)
  let a : Sample η := ⟨i.θ,i.mono,i.one,F.s i.m,i.hs.trans hρ,u,v,w,n,hu,hv,hw⟩
  have rd {k : ℕ} (v : FieldFamily k) (x : FourierSeedTube.P) (l : Fin k) :
      reading i.θ v n x l=series (Finset.range (n+1)) i.θ v x l := ambient_pullback _ _ _ _
  have iz : i.z = orbitAt F M G H i.m i.θ (n+1) := congrArg _ hn
  refine ⟨a,rfl,rfl,?_⟩
  rw [iz,orbitAt,ChosenOrbitSolver.on_orbit]
  apply Prod.ext
  · funext x k; change _+reading i.θ u n x k=_; rw [rd]; rfl
  · apply Prod.ext
    · funext x k; change _+reading i.θ v n x k=_; rw [rd]; rfl
    · funext x; change _+reading i.θ w n x 0=_; rw [rd]; rfl

/-- Covers the seed using empty data at the exact virtual preceding cutoff. -/
theorem Index.represents (i : Index F ρ M G H) {η : ℝ} (hρ : ρ≤η) :
    ∃ a : Sample η, a.s=F.s i.m ∧ a.scale=i.prev ∧ NewtonMetricResidualGrowth.SampleState a=i.z := by
  cases hn : i.n with
  | zero =>
    obtain ⟨a,sa,pa,za⟩ := zero_sample (F.s i.m) i.prev ((abs_nonneg _).trans (i.hs.trans hρ)) (i.hs.trans hρ) i.prev_one
    refine ⟨a,sa,pa,za.trans ?_⟩
    change _=orbitAt F M G H i.m i.θ i.n; rw [hn]; rfl
  | succ n =>
    obtain ⟨a,s,p,z⟩ := successor i hρ n hn
    exact ⟨a,s,by simpa [Index.prev,hn] using p,z⟩

#print axioms Index.represents
end
end Schlafli.NewtonGuardedOrbitFamily
