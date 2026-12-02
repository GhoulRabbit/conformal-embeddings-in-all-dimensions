import Schlafli.PhysicalNewtonResidual
import Schlafli.SeeleyFrechetSup
import Schlafli.ChosenOrbitSolver

namespace Schlafli.PhysicalNewtonResidual
open Set ParameterVariation ConcreteNewtonStage SeeleyNewtonTorus NewtonTorusSmoothing
open scoped ContDiff Topology
noncomputable section

private theorem domain_closure : domain ⊆ closure core := by
  intro x hx
  rw [core,closure_ball _ (by norm_num : (1/128:ℝ) ≠ 0)]
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1/128:ℝ))).mpr
  intro i
  exact abs_le.mpr ⟨by linarith [(hx i).1],(hx i).2⟩

/-- The open solving core is dense in the *closed* extension cube.  Thus
the extension consumes no collar in any stage of the Newton iteration. -/
theorem norm_of_core (k : ℕ) : ∃ K : ℝ, 0≤K ∧ ∀ (d : Data) (i j : Fin 3) (A : ℝ),
    ContDiffOn ℝ ∞ (d i j) solveBall →
    (∀ m ≤ k, ∀ x∈core, ‖iteratedFDeriv ℝ m (d i j) x‖ ≤ A) →
    normAt k (extendData d i j) ≤ K*A := by
  obtain ⟨K,hK,bd⟩ := fixedDataFrechetSup k
  refine ⟨K,hK,fun d i j A hs h => ?_⟩
  obtain ⟨f,hf,_,agr⟩ := smoothRepresentativeGerm _ hs
  have ider (x : T) (hx : x ∈ domain) (m : ℕ) :
      iteratedFDeriv ℝ m (d i j) x = iteratedFDeriv ℝ m f x := by
    have e := agr x hx
    have v : d i j =ᶠ[𝓝[univ] x] f := by simpa only [nhdsWithin_univ] using e
    simpa only [iteratedFDerivWithin_univ] using v.iteratedFDerivWithin_eq (𝕜:=ℝ) e.eq_of_nhds m
  have hA := (norm_nonneg _).trans (h 0 (Nat.zero_le _) 0 core_properties.2.2)
  apply bd _ _ _ A hA hs
  intro m hm x hx
  rw [ider x hx m]
  have low : core ⊆ {y | ‖iteratedFDeriv ℝ m f y‖ ≤ A} := by
    intro y hy
    change ‖iteratedFDeriv ℝ m f y‖ ≤ A
    rw [← ider y (core_subset hy) m]
    exact h m hm y hy
  have closed : IsClosed {y | ‖iteratedFDeriv ℝ m f y‖ ≤ A} := isClosed_le
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞) ≤ ⊤))).norm continuous_const
  exact closure_minimal low closed (domain_closure hx)

/-- One stage-independent extension constant transfers both the linear
Fourier tail and the quadratic increment to the actual normAt k of the
next orbit residual.  A true metric need be smooth only on the fixed
slightly larger ball; the linear solution is needed only on the core. -/
theorem orbit_spectral (k : ℕ) : ∃ K : ℝ, 0≤K ∧
    ∀ (g : ConcreteNewtonStage.Metric) (r s : ℝ) (θ : ℕ → ℝ) (solver : State → Data → Raw)
    (seed : State) (hs : Regular seed)
    (_ : ∀ i j, ContDiffOn ℝ ∞ (fun x => g (r • x) i j) solveBall)
    (n : ℕ) (M δ cap ε : ℝ),
    let z := orbit g r s θ solver seed n
    let a := rawStep g r s θ solver seed n
    let hz := orbit_regular g r s θ solver seed hs n
    let hd := update_regular (θ n) a
    ∀ hv : Regular (full a), SolvesOn g r s core z (full a) → δ≤cap →
    (∀ x ∈ core, boundedState k x z hz M) →
    (∀ x ∈ core, boundedState k x (update (θ n) a) hd δ) →
    (∀ x ∈ core, boundedState k x (full (tail (θ n) a)) ((full_tail (θ n) a) ▸ hv.sub hd) ε) →
    ∀ i j, normAt k (extendData (entries g r s (orbit g r s θ solver seed (n+1))) i j) ≤
      K*(linearCost (NewtonPointJetGauge.constant k*|s|) (NewtonPointJetGauge.constant k) M*ε +
        quadraticCost (NewtonPointJetGauge.constant k*|s|) (NewtonPointJetGauge.constant k) M cap*δ^2) := by
  obtain ⟨K,hK,b⟩ := norm_of_core k
  refine ⟨K,hK,?_⟩
  intro g r s θ solver seed hs hg n M δ cap ε
  dsimp only
  intro hv sol lim bg cut tl i j
  apply b
  · have z := orbit_regular g r s θ solver seed hs (n+1)
    exact ChosenOrbitSolver.entries_smooth hg z.u z.v z.w i j
  · intro m hm x hx
    exact orbit_step g r s θ solver seed hs n core_properties.1 k M δ cap ε hv
      sol lim bg cut tl m hm x hx i j

/-- The scalar residual used by the guarded iteration, with all nine ordered
coordinate entries of the symmetric metric. -/
def errorNorm (k : ℕ) (d : Data) : ℝ := ∑ i, ∑ j, normAt k (extendData d i j)

theorem errorNorm_nonneg (k : ℕ) (d : Data) : 0 ≤ errorNorm k d :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))

theorem errorNorm_entry (k : ℕ) (d : Data) (i j : Fin 3) :
    normAt k (extendData d i j) ≤ errorNorm k d := by
  apply (Finset.single_le_sum (f:=fun l => normAt k (extendData d i l))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (f:=fun t => ∑ l, normAt k (extendData d t l))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Finset.mem_univ i)

theorem orbit_total (k : ℕ) : ∃ K : ℝ, 0≤K ∧
    ∀ (g : ConcreteNewtonStage.Metric) (r s : ℝ) (θ : ℕ → ℝ) (solver : State → Data → Raw)
    (seed : State) (hs : Regular seed)
    (_ : ∀ i j, ContDiffOn ℝ ∞ (fun x => g (r • x) i j) solveBall)
    (n : ℕ) (M δ cap ε : ℝ),
    let z := orbit g r s θ solver seed n
    let a := rawStep g r s θ solver seed n
    let hz := orbit_regular g r s θ solver seed hs n
    let hd := update_regular (θ n) a
    ∀ hv : Regular (full a), SolvesOn g r s core z (full a) → δ≤cap →
    (∀ x ∈ core, boundedState k x z hz M) →
    (∀ x ∈ core, boundedState k x (update (θ n) a) hd δ) →
    (∀ x ∈ core, boundedState k x (full (tail (θ n) a)) ((full_tail (θ n) a) ▸ hv.sub hd) ε) →
    errorNorm k (entries g r s (orbit g r s θ solver seed (n+1))) ≤
      K*(linearCost (NewtonPointJetGauge.constant k*|s|) (NewtonPointJetGauge.constant k) M*ε +
        quadraticCost (NewtonPointJetGauge.constant k*|s|) (NewtonPointJetGauge.constant k) M cap*δ^2) := by
  obtain ⟨K,hK,bd⟩ := orbit_spectral k
  refine ⟨9*K,by positivity,?_⟩
  intro g r s θ solver seed hs hg n M δ cap ε
  dsimp only
  intro hv sol lim bg cut tl
  have e := bd g r s θ solver seed hs hg n M δ cap ε hv sol lim bg cut tl
  exact (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => e i j))).trans_eq
    (by simp only [Fin.sum_univ_three]; ring)

/-- Fixed polynomial growth of the allowed step size can be absorbed into the
Newton loss. The leading constant is independent of the requested tail order. -/
theorem absorb {S J M K P C x δ cap ε E F H measured : ℝ} {D q m : ℕ}
    (hs : 0≤S) (hj : 0≤J) (hm : 0≤M) (hk : 0≤K) (hc : 0≤C)
    (hx : 1≤x) (hd : 0≤δ)
    (hcap : cap≤C*x^D) (step : δ≤P*x^q*E + H/x^(m+D))
    (discard : ε≤F/x^m)
    (res : measured ≤ K*(linearCost S J M*ε+quadraticCost S J M cap*δ^2)) :
    measured ≤ (2*K*quadraticCost S J M C*P^2)*x^(2*(q+D))*E^2+
      (K*(linearCost S J M*F+2*quadraticCost S J M C*H^2))/x^m := by
  have xp := lt_of_lt_of_le zero_lt_one hx
  have hL : 0≤linearCost S J M := by unfold linearCost; positivity
  have hQ : 0≤quadraticCost S J M C := by unfold quadraticCost; positivity
  let Q := quadraticCost S J M C
  let L := linearCost S J M
  have xD := one_le_pow₀ (n:=D) hx
  have quad0 : 0 ≤ (J+S*M)*(2+3*S)+S*(6*J+2*(2+3*S)*M) := by positivity
  have coef : quadraticCost S J M cap ≤ Q*x^D := by
    have first : quadraticCost S J M cap ≤ quadraticCost S J M (C*x^D) := by
      unfold quadraticCost
      gcongr
    apply first.trans
    dsimp [Q,quadraticCost]
    nlinarith only [mul_le_mul_of_nonneg_left xD quad0]
  have sq : δ^2 ≤ 2*(P*x^q*E)^2 + 2*(H/x^(m+D))^2 :=
    (pow_le_pow_left₀ hd step 2).trans (by nlinarith only [sq_nonneg (P*x^q*E-H/x^(m+D))])
  have poly : x^(D+2*q) ≤ x^(2*(q+D)) := pow_le_pow_right₀ hx (by omega)
  have main : (Q*x^D)*(2*(P*x^q*E)^2) ≤ (2*Q*P^2)*x^(2*(q+D))*E^2 := by
    calc
      _ = (2*Q*P^2*E^2)*x^(D+2*q) := by rw [pow_add,mul_comm 2 q,pow_mul]; ring
      _ ≤ (2*Q*P^2*E^2)*x^(2*(q+D)) := mul_le_mul_of_nonneg_left poly (by dsimp only [Q]; positivity)
      _ = _ := by ring
  have tailbd : (Q*x^D)*(2*(H/x^(m+D))^2) ≤ (2*Q*H^2)/x^m := by
    have small : 1 ≤ x^(m+D) := one_le_pow₀ hx
    have ec : (Q*x^D)*(2*(H/x^(m+D))^2) = ((2*Q*H^2)/x^m)/x^(m+D) := by
      rw [pow_add]; field_simp; ring
    rw [ec]
    exact div_le_self (by dsimp only [Q]; positivity) small
  have nl := mul_le_mul coef sq (sq_nonneg δ) (mul_nonneg hQ (pow_nonneg xp.le D))
  rw [mul_add] at nl
  have b := add_le_add (mul_le_mul_of_nonneg_left discard hL) (nl.trans (add_le_add main tailbd))
  apply res.trans ((mul_le_mul_of_nonneg_left b hk).trans_eq ?_)
  dsimp only [Q,L]
  ring

private theorem bound_min (k : ℕ) (x : T) (z : State) (h : Regular z) {a b : ℝ}
    (u : boundedState k x z h a) (v : boundedState k x z h b) :
    boundedState k x z h (min a b) :=
  ⟨le_min u.1 v.1,fun i => ⟨fun l => le_min ((u.2 i).1 l) ((v.2 i).1 l),
    fun l => le_min ((u.2 i).2 l) ((v.2 i).2 l)⟩⟩

/-- The measured error, cutoff exponent, and leading coefficient of the
actual nine-entry Newton recurrence are uniform even as the base metric,
the starting scale and |s|≤1 vary. The chosen tail order only changes its
own coefficient. No separate smallness condition on the retained step. -/
theorem uniform_step (k q D : ℕ) (M C P : ℝ) (mh : 0≤M) (ch : 0≤C) (ph : 0≤P)
    (F H : ℕ → ℝ) (fh : ∀ m,0≤F m) (hh : ∀ m,0≤H m) :
    ∃ B : ℝ, 0≤B ∧ ∀ m : ℕ, ∃ Z : ℝ, 0≤Z ∧
    ∀ (g : ConcreteNewtonStage.Metric) (r s : ℝ), |s|≤1 → ∀ (θ : ℕ→ℝ) (solver : State→Data→Raw)
    (seed : State) (hs : Regular seed)
    (_ : ∀ i j, ContDiffOn ℝ ∞ (fun x => g (r • x) i j) solveBall)
    (n : ℕ), 1≤θ n →
    let z := orbit g r s θ solver seed n
    let a := rawStep g r s θ solver seed n
    let e := errorNorm k (entries g r s z)
    let hz := orbit_regular g r s θ solver seed hs n
    let hd := update_regular (θ n) a
    ∀ hv : Regular (full a), SolvesOn g r s core z (full a) →
    (∀ x∈core, boundedState k x z hz M) →
    (∀ x∈core, boundedState k x (update (θ n) a) hd (C*(θ n)^D)) →
    (∀ x∈core, boundedState k x (update (θ n) a) hd (P*(θ n)^q*e+H (m+D)/(θ n)^(m+D))) →
    (∀ x∈core, boundedState k x (full (tail (θ n) a)) ((full_tail (θ n) a) ▸ hv.sub hd) (F m/(θ n)^m)) →
    errorNorm k (entries g r s (orbit g r s θ solver seed (n+1))) ≤
      B*(θ n)^(2*(q+D))*e^2+Z/(θ n)^m := by
  obtain ⟨K,hK,bd⟩ := orbit_total k
  let J := NewtonPointJetGauge.constant k
  have jp : 0≤J := zero_le_one.trans (NewtonPointJetGauge.positive k)
  let L := linearCost J J M
  let Q := quadraticCost J J M C
  have lp : 0≤L := by dsimp only [L,linearCost]; positivity
  have qp : 0≤Q := by dsimp only [Q,quadraticCost]; positivity
  refine ⟨2*K*Q*P^2,by positivity,fun m =>
    ⟨K*(L*F m+2*Q*(H (m+D))^2),by have := fh m; positivity,?_⟩⟩
  intro g r s one θ solver seed hs hg n hn
  dsimp only
  intro hv sol bg coarse fine discarded
  let E := errorNorm k (entries g r s (orbit g r s θ solver seed n))
  let t := θ n
  have e0 : 0≤E := errorNorm_nonneg _ _
  have tp : 0<t := lt_of_lt_of_le zero_lt_one hn
  have t0 := tp.le
  let δ := min (C*t^D) (P*t^q*E+H (m+D)/t^(m+D))
  have hnδ : 0≤δ := le_min (mul_nonneg ch (pow_nonneg t0 _))
    (add_nonneg (mul_nonneg (mul_nonneg ph (pow_nonneg t0 _)) e0)
      (div_nonneg (hh _) (pow_nonneg t0 _)))
  have z := bd g r s θ solver seed hs hg n M δ (C*t^D) (F m/t^m) hv sol
    (min_le_left _ _) bg (fun x hx => bound_min _ _ _ _ (coarse x hx) (fine x hx)) discarded
  have sp := mul_nonneg jp (abs_nonneg s)
  have le : J*|s|≤J := mul_le_of_le_one_right jp one
  have ld : linearCost (J*|s|) J M ≤ L := by
    dsimp only [linearCost,L]; gcongr
  have qd : quadraticCost (J*|s|) J M C ≤ Q := by
    dsimp only [quadraticCost,Q]; gcongr
  have hb := absorb (P:=P) (C:=C) (D:=D) (m:=m) (q:=q) (F:=F m) (H:=H (m+D)) sp jp mh hK ch hn
    hnδ le_rfl (min_le_right _ _) le_rfl z
  apply hb.trans
  change _ ≤ (2*K*Q*P^2)*t^(2*(q+D))*E^2+(K*(L*F m+2*Q*(H (m+D))^2))/t^m
  have fe := fh m
  gcongr

/-- The chosen physical inverse already supplies global smoothness of its
extended Fourier components and its true metric equation on the Newton core. -/
theorem issued_actual (g : ConcreteNewtonStage.Metric) (r s M G H : ℝ) (z : State) (hz : Regular z)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g (r • x) i j) solveBall)
    (issued : ChosenStageSolver.Issued M G H s z (entries g r s z)) :
    let a := ChosenStageSolver.solve M G H s z (entries g r s z)
    Regular (full a) ∧ SolvesOn g r s core z (full a) := by
  dsimp only
  constructor
  · obtain ⟨c,eq⟩ := issued
    rw [eq]
    refine ⟨contDiff_pi.mpr (fun i => ?_),contDiff_pi.mpr (fun i => ?_),?_⟩
    · exact NewtonFullField.real_smooth _ (ChosenStageSolver.coordinate_energy c (.inl i))
    · exact NewtonFullField.real_smooth _ (ChosenStageSolver.coordinate_energy c (.inr i.castSucc))
    · exact NewtonFullField.real_smooth _ (ChosenStageSolver.coordinate_energy c (.inr 2))
  · apply solves_of_extension g r s core_properties.1 z _ _ (fun _ _ => ⟨rfl,rfl,rfl⟩)
    intro x hx p q
    have hc (i j) : ContinuousOn (entries g r s z i j) domain :=
      (ChosenOrbitSolver.entries_smooth hg hz.u hz.v hz.w i j).continuousOn.mono
        (SeedFourierBallInverse.contains_box (by norm_num : (1/128:ℝ)<1/100))
    exact ChosenStageSolver.metric_law issued hc x hx p q

#print axioms issued_actual
#print axioms uniform_step
#print axioms orbit_total
#print axioms absorb
#print axioms norm_of_core
#print axioms orbit_spectral
end
end Schlafli.PhysicalNewtonResidual
