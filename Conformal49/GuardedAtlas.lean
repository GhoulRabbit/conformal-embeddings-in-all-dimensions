import Conformal49.GuardedPackets
import Conformal49.CommonModeAtlas
import Conformal49.AtlasFields

/-! Joint estimates on the original physical solution profile and its
normalized residual. Both constants precede the radius and direction. -/
namespace Conformal49.GuardedAtlas
open Set Filter Metric Matrix GuardedFamilies GuardedWaves BackgroundChartFamily
open Schlafli.FourDimReconstruction Schlafli.FourSymbolStability HamiltonFamily
open ReferenceRays (PhaseSpace)
open AmplitudeHierarchy (history)
open OscillatoryEstimates
open scoped ContDiff Topology Interval
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
variable {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)
variable {f : ι → PhaseSpace → E}

theorem paired (jf : GuardedChart.Fixed (input (ball (0:E) R) G) (CommonTransportGeometry.initial d) f)
    {D : Set PhaseSpace} (do' : IsOpen D)
    (line : ∀ i q, q ∈ D → ∀ t ∈ uIcc 0 T, (t,q) ∈ a.terminal i)
    (positions : ∀ q ∈ D, q.1 ∈ ball (0:E) R) (N : ℕ) (j : Fin 4) :
    ∃ l : ℕ, ∀ n (S : Set ι) (P : ι → ℝ) (_ : ∀ i, 1 ≤ P i),
    (input (ball (0:E) R) G).test S P l (n+l) → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ∈ S, ∀ r ≥ 1, ∀ s ≤ n, ∀ q ∈ D,
      ‖iteratedFDeriv ℝ s (FieldOrder.profile (a.object i).solver (f i) T N j r) q‖ ≤ C*(P i+r)^s ∧
      ‖iteratedFDeriv ℝ s (fun z => ModeField.error (a.object i).solver (f i) T (frequency r) N z j) q‖ ≤
        C*(P i+r)^s/r^(N+1) := by
  have field := GuardedPackets.profiles a jf do' line positions N j
  have rem := (GuardedPackets.residuals a jf N j).time_integral a.terminal_open (fun _ => do') line
  obtain ⟨l,run⟩ := field.finite
  obtain ⟨m,run'⟩ := rem.finite
  let B := input (ball (0:E) R) G
  refine ⟨max l m,?_⟩
  intro n S P p1 test
  obtain ⟨A,an,cap⟩ := run 0 n S P p1 (B.weaken p1 (by omega) (by omega) test)
  obtain ⟨H,hn,err⟩ := run' 0 n S P p1 (B.weaken p1 (by omega) (by omega) test)
  refine ⟨max A H,an.trans (le_max_left ..),?_⟩
  intro i hi r hr s hs q hq
  have rp := zero_lt_one.trans_le hr
  have pn := zero_le_one.trans (p1 i)
  have zn := pow_nonneg (add_nonneg pn rp.le) s
  have val := cap i hi r hr s hs q hq
  have remBound := err i hi r hr s hs q hq
  simp only [Nat.zero_add,Nat.sub_zero,pow_zero,mul_one] at val remBound
  refine ⟨val.trans (mul_le_mul_of_nonneg_right (le_max_left ..) zn),?_⟩
  let u := ParameterIntegral.integral T (fun z => FiniteWaves.residual (a.object i).solver
    (history (a.object i).solver (f i) N) (frequency r) z j)
  have eqn : (fun z => ModeField.error (a.object i).solver (f i) T (frequency r) N z j) =
      fun z => ((frequency r)^(N+3))⁻¹ * u z := by funext z; exact div_eq_inv_mul _ _
  rw [eqn]
  have su : ContDiffAt ℝ s u q := ((rem.smooth i r hr).contDiffAt (do'.mem_nhds hq)).of_le (WithTop.coe_le_coe.mpr le_top)
  apply (WaveTail.scaled_norm su _).trans
  rw [norm_inv,norm_pow,norm_frequency rp.le]
  apply (mul_le_mul_of_nonneg_left remBound (inv_nonneg.mpr (pow_nonneg rp.le _))).trans
  calc
    _ = H*(P i+r)^s/r^(N+1) := by rw [show N+3 = (N+1)+2 by omega,pow_add]; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) zn) (pow_nonneg rp.le _)

def reindex {κ : Type} (u : κ → ι) : Family (fun i => G (u i)) R T d b where
  d_pos := a.d_pos
  room := a.room
  smooth i := a.smooth (u i)
  object i := a.object (u i)
  S := a.S
  compact := a.compact
  regular := a.regular
  inside i := a.inside (u i)
  clock i := a.clock (u i)
  base i := a.base (u i)
  scaleBounds := a.scaleBounds
  scaleBounds_nonneg := a.scaleBounds_nonneg
  scaleControl i := a.scaleControl (u i)

def starting (χ : E → ℝ) (v : E) (q : PhaseSpace) : E := χ q.1 • v

theorem initial_jets (B : Budget ι) (d : ℝ) (χ : E → ℝ) (sc : ContDiff ℝ ord χ) (v : E) :
    GuardedChart.Fixed B (CommonTransportGeometry.initial d) (fun _ => starting χ v) := by
  have sm : ContDiff ℝ ord (starting χ v) := (sc.comp contDiff_fst).smul contDiff_const
  let K := closedBall (0:E) d ×ˢ closedBall (0:E) (5/4)
  have compact : IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  refine ⟨fun _ => sm.contDiffOn,0,?_⟩
  intro l n S P p1 _
  obtain ⟨A,an,cap⟩ := FiniteModelFamily.compact_jets univ isOpen_univ _ sm.contDiffOn K compact (subset_univ _) n
  refine ⟨A,an,?_⟩
  intro i _ q hq
  exact (cap q ⟨ball_subset_closedBall hq.1,ball_subset_closedBall hq.2⟩ n le_rfl).trans
    (le_mul_of_one_le_right an (one_le_pow₀ (p1 i)))

abbrev region (d : ℝ) : Set PhaseSpace := ball (0:E) (3*d/4) ×ˢ ball (0:E) (5/4)
abbrev Scale := {r : ℝ // 1 ≤ r}

theorem basis (hT : 0 < T) (χ : E → ℝ) (sχ : ContDiff ℝ ord χ) (N : ℕ) :
    ∃ L : ℕ, ∀ n M, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (P : ℝ), 1 ≤ P →
    GuardedJets.On (ball (0:E) R) (G i) L (n+L) P M →
    ∀ (v j : Fin 4) (r : ℝ), 1 ≤ r → ∀ s ≤ n, ∀ q ∈ region d,
      ‖iteratedFDeriv ℝ s (FieldOrder.profile (a.object i).solver (starting χ (unitVector v)) T N j r) q‖ ≤ C*(P+r)^s ∧
      ‖iteratedFDeriv ℝ s (fun z => ModeField.error (a.object i).solver (starting χ (unitVector v)) T (frequency r) N z j) q‖ ≤
        C*(P+r)^s/r^(N+1) := by
  let A := reindex a (Prod.fst : ι × Scale → ι)
  let B := input (ball (0:E) R) (fun k : ι × Scale => G k.1)
  have dom : IsOpen (region d) := isOpen_ball.prod isOpen_ball
  have line (k : ι × Scale) (q : PhaseSpace) (hq : q ∈ region d) (t : ℝ) (ht : t ∈ uIcc 0 T) : (t,q) ∈ A.terminal k := by
    rw [uIcc_of_le hT.le] at ht
    exact (A.object k).tube_sub ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hq⟩
  have positions (q : PhaseSpace) (hq : q ∈ region d) : q.1 ∈ ball (0:E) R :=
    Metric.ball_subset_ball (by linarith [a.room,a.d_pos]) hq.1
  choose loss run using fun k : Fin 4 × Fin 4 =>
    paired A (initial_jets B d χ sχ (unitVector k.1)) dom line positions N k.2
  let L := Finset.univ.sup loss
  have ll (k : Fin 4 × Fin 4) : loss k ≤ L := Finset.le_sup (f := loss) (Finset.mem_univ k)
  refine ⟨L,?_⟩
  intro n M mn
  let P (k : ι × Scale) : ℝ := k.2.1
  have p1 (k) : 1 ≤ P k := k.2.2
  let S := {k : ι × Scale | GuardedJets.On (ball (0:E) R) (G k.1) L (n+L) (P k) M}
  have raw : B.test S P L (n+L) := ⟨M,mn,fun _ h => h⟩
  choose C cn cap using fun k => run k n S P p1 (B.weaken p1 (ll k) (Nat.add_le_add_left (ll k) _) raw)
  let H := ∑ k, C k
  refine ⟨H,Finset.sum_nonneg (fun k _ => cn k),?_⟩
  intro i freq hf input v j r hr s hs q hq
  let k : ι × Scale := (i,⟨freq,hf⟩)
  have box := cap (v,j) k input r hr s hs q hq
  have ch : C (v,j) ≤ H := Finset.single_le_sum (fun e _ => cn e) (Finset.mem_univ _)
  have weight := pow_nonneg (add_nonneg (zero_le_one.trans hf) (zero_le_one.trans hr)) s
  exact ⟨box.1.trans (mul_le_mul_of_nonneg_right ch weight),box.2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ch weight) (pow_nonneg (zero_le_one.trans hr) _))⟩

end
end Conformal49.GuardedAtlas
