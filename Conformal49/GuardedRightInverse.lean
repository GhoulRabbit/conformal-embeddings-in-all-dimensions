import Conformal49.GuardedInverse

/-! Physical right inverses on one fixed neighborhood of the analytic seed.
The constants are chosen before the background, forcing, and common scale. -/
namespace Conformal49.GuardedRightInverse
open Set Metric TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open GuardedAtlas GuardedInverse VectorParametrix PhysicalJetBounds
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

def Window (G : E → W) (R b ρ t : ℝ) (L : ℕ) (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ f : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (f i) (ball 0 ρ)) →
    ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (ball 0 b)) ∧
      (∀ x ∈ ball 0 t, ∀ i, reducedOperator G u x i = f i x) ∧
      ∀ n Q M B D H, 1 ≤ Q → 0 ≤ M → GuardedJets.On (ball 0 R) G L (n+8+L) Q M →
        0 ≤ B → 0 ≤ D → 0 ≤ H → (∀ i x, x ∈ ball 0 ρ → ‖f i x‖ ≤ B) →
        (∀ i, JetsOn (ball 0 ρ) (f i) 8 D) → (∀ i, JetsOn (ball 0 ρ) (f i) (n+8) H) →
        ∀ i, JetsOn (ball 0 b) (u i) n (K n M*(B*Q^(n+8)+D*Q^n+H))

attribute [local irreducible] pivot reducedOperator

theorem at_reference {O F sc} (ref : Reference O F sc) :
    ∃ (R b η : ℝ) (k L : ℕ), 0 < R ∧ 0 < b ∧ 0 < η ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
    ∀ ρ > 0, ρ ≤ R → ∃ t > 0, t ≤ min b ρ ∧
      ∃ K : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ K n M) ∧ ∀ G : E → W,
      ContDiffOn ℝ ord G (ball (0:E) R) → JetsOn (ball (0:E) R) (G-inChart F) k η →
        (∀ x ∈ ball 0 R, (pivot G x).det ≠ 0) ∧ Window G R b ρ t L K := by
  obtain ⟨R,ε,b,L,hR,he,hb,dom,a,inner,cap⟩ := GuardedAtlas.at_reference ref 8
  let U := ball (0:E) R
  let A := inChart F
  let η := min (ε/2) 1
  have hp : 0 < η := lt_min (half_pos he) zero_lt_one
  have ltε : η < ε := (min_le_left ..).trans_lt (half_lt_self he)
  have space := ref.isOpen.preimage splitChart.continuous
  have smooth : ContDiffOn ℝ ord A (splitChart ⁻¹' O) := (ReferenceOperator.inChart_analytic ref).contDiffOn_of_completeSpace
  have sa : ContDiffOn ℝ ord A U := smooth.mono (ball_subset_closedBall.trans dom)
  obtain ⟨N,nn,c⟩ := FiniteModelFamily.compact_jets _ space A smooth _ (isCompact_closedBall (0:E) R) dom L
  have seed : JetsOn U A L N := fun j hj x hx => c x (ball_subset_closedBall hx) j hj
  obtain ⟨D,dn,lc⟩ := cap 0 (η+N) (add_nonneg hp.le nn)
  choose P pn bound using fun (n : ℕ) (M : ℝ) => cap (n+8) (max 0 M) (le_max_left ..)
  refine ⟨R,b,η,max L 4,L,hR,hb,hp,dom,?_⟩
  intro ρ hρ _
  obtain ⟨t,ht,sub,C,cn,solve⟩ := GuardedInverse.on_balls (x₀ := (0:E)) hb hρ dn
  refine ⟨t,ht,sub,fun n M => C n (P n M),fun n M => cn n _,?_⟩
  intro G sg diff
  have near (x : E) (hx : x ∈ U) :=
    (BackgroundDifferences.fourth_distance isOpen_ball sg sa hp.le (lower_order diff (le_max_right ..)) hx).trans_lt ltε
  let i : BackgroundChartFamily.Eligible A R ε := ⟨G,sg,near⟩
  have bg := BackgroundDifferences.add_reference isOpen_ball sg sa (lower_order diff (le_max_left ..)) seed
  have gl : GuardedJets.On U i.1 L (0+L) 1 (η+N) := GuardedJets.one.mpr (by simpa using bg)
  have wl := lc i 1 le_rfl gl
  let Regular (J : E → W) := ∀ x ∈ ball (0:E) R, (pivot J x).det ≠ 0
  have pFromAtlas := (inner i).2
  have pi : Regular i.1 := by
    intro x hx
    have test := pFromAtlas x hx
    with_reducible exact test
  have pg : Regular G := Eq.mp (congrArg Regular (show i.1 = G from rfl)) pi
  have lo (j : Fin 4) (k : Mode) (v : Fin 4) (x : E) (hx : x ∈ ball 0 (a i).inner) :
      ‖(a i).defectAt (unitVector j) 8 (angles k) (radius k) v x‖ ≤ D/radius k^8 := by
    have bnd := (wl 0 le_rfl j v (angles k) (radius k) (radius_ge k) x hx).2
    simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at bnd
    exact bnd.trans (div_le_div_of_nonneg_left dn (pow_pos (radius_pos k) _)
      (pow_le_pow_right₀ (radius_ge k) (by decide : 8 ≤ 8+1)))
  have out := solve (a i) (inner i).1 isOpen_ball i.2.1 (inner i).2 lo
  refine ⟨pg,?_⟩
  intro f sf
  obtain ⟨u,su,eq,est⟩ := out f sf
  refine ⟨u,(inner i).1 ▸ su,eq,?_⟩
  intro n Q M B D H q1 mn raw bn dn hn lb md hi v
  have w := bound n M i Q q1 (GuardedJets.mono_bound raw q1 (le_max_right ..))
  exact (inner i).1 ▸ est n Q (P n M) B D H q1 (pn n _) w bn dn hn lb md hi v

theorem constructed : ∃ O F sc, Reference O F sc ∧
    ∃ (R b η : ℝ) (k L : ℕ), 0 < R ∧ 0 < b ∧ 0 < η ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
    ∀ ρ > 0, ρ ≤ R → ∃ t > 0, t ≤ min b ρ ∧
      ∃ K : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ K n M) ∧ ∀ G : E → W,
      ContDiffOn ℝ ord G (ball (0:E) R) → JetsOn (ball (0:E) R) (G-inChart F) k η →
        (∀ x ∈ ball 0 R, (pivot G x).det ≠ 0) ∧ Window G R b ρ t L K := by
  obtain ⟨O,F,sc,ref⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,sc,ref,at_reference ref⟩

end
end Conformal49.GuardedRightInverse
