import Conformal49.MetricRowBounds
import Conformal49.GuardedRightInverse

/-! The genuine metric differential on a fixed core. A single variation
works at every scale and order. At scale Q the estimate loses nine powers,
independently of the order of the norm. -/
namespace Conformal49.MetricExactWindow
open Set Filter Metric PhysicalJetBounds MetricCoefficientBounds MetricRowBounds
open ReferenceNeighborhood (Jet jet)
open ReferenceOperator (inChart splitChart)
open ReferenceFourOriginal (Reference)
open Schlafli Schlafli.FourDimReconstruction
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 5000

def Exact (G : E → W) (a : E → ℝ) (R ρ t : ℝ) (L : ℕ) (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ H : Tensor, (∀ i j, ContDiffOn ℝ ord (fun x => H x i j) (ball 0 ρ)) →
    (∀ x ∈ ball 0 ρ, ∀ i j, H x i j = H x j i) →
    ∃ (V : E → W) (β : E → ℝ), ContDiffOn ℝ ord V (ball 0 t) ∧ ContDiffOn ℝ ord β (ball 0 t) ∧
      (∀ x ∈ ball 0 t, ∀ i j, firstVariation G V a β x i j = H x i j) ∧
      ∀ n Q M B, 1 ≤ Q → 0 ≤ M → 0 ≤ B → GuardedJets.On (ball 0 R) G (L+2) (n+L+11) Q M →
        ScaledJets.On (ball 0 ρ) a (n+9) Q M →
        (∀ i j, ScaledJets.On (ball 0 ρ) (fun x => H x i j) (n+9) Q B) →
        ScaledJets.On (ball 0 t) V n Q (K n M*B*Q^9) ∧ ScaledJets.On (ball 0 t) β n Q (K n M*B*Q^9)

private theorem cost_nonneg (n : ℕ) {C : ℝ} (cn : 0 ≤ C) :
    0 ≤ forcingCost n C ∧ 0 ≤ reconstructionCost n C := by
  constructor
  · unfold forcingCost; positivity
  · unfold reconstructionCost
    have z := velocityMap.opNorm_nonneg
    positivity

private theorem weaker {U V : Set E} (sub : V ⊆ U) {G : E → W} {k l n m : ℕ}
    {Q M : ℝ} (h : GuardedJets.On U G k n Q M) (q1 : 1 ≤ Q) (mn : 0 ≤ M)
    (lk : l ≤ k) (ms : m ≤ n) : GuardedJets.On V G l m Q M := fun s hs x hx =>
  (h s (hs.trans ms) x (sub hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ q1 (Nat.sub_le_sub_left lk s)) mn)

private theorem small_caps {U V : Set E} {G : E → W} {a : E → ℝ} {n m : ℕ} {Q C : ℝ}
    (c : Caps U G a n Q C) (sub : V ⊆ U) (mn : m ≤ n) : Caps V G a m Q C :=
  ⟨fun i k hk x hx => c.entries i k (hk.trans mn) x (sub hx),
    fun k hk x hx => c.scale k (hk.trans mn) x (sub hx),
    fun k hk x hx => c.inverseScale k (hk.trans mn) x (sub hx)⟩

private def total (K : ℕ → ℝ → ℝ) (n : ℕ) (M : ℝ) := ∑ k ∈ Finset.range (n+2), K k M

theorem from_reduced {R b ρ t l : ℝ} {L : ℕ} (rR : ρ ≤ R) (sub : t ≤ min b ρ)
    (S : Set Jet) (cs : IsCompact S) (reg : S ⊆ regular) (lp : 0 < l)
    (K : ℕ → ℝ → ℝ) (kn : ∀ n M, 0 ≤ K n M) :
    ∃ D : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ D n M) ∧ ∀ G : E → W,
      ContDiffOn ℝ ord G (ball 0 R) → MapsTo (jet G) (ball 0 ρ) S →
      (∀ x ∈ ball 0 R, (pivot G x).det ≠ 0) → GuardedRightInverse.Window G R b ρ t L K →
      ∀ a : E → ℝ, ContDiffOn ℝ ord a (ball 0 ρ) → (∀ x ∈ ball 0 ρ, l ≤ a x) → Exact G a R ρ t L D := by
  choose C cn high using fun n M => uniform S cs reg l lp (n+9) (max 0 M) (le_max_left ..)
  let D (n : ℕ) (M : ℝ) := reconstructionCost n (C n M)*(3*total K n M*forcingCost (n+9) (C n M)+1)
  have tn (n M) : 0 ≤ total K n M := Finset.sum_nonneg fun j _ => kn j M
  refine ⟨D,fun n M => mul_nonneg (cost_nonneg n (cn n M)).2
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tn n M)) (cost_nonneg _ (cn n M)).1) zero_le_one),?_⟩
  intro G sg inside piv solve a sa low H sh symm
  have rb := ball_subset_ball (x := (0:E)) rR
  have tb := ball_subset_ball (x := (0:E)) (sub.trans (min_le_left ..))
  have tr := ball_subset_ball (x := (0:E)) (sub.trans (min_le_right ..))
  have pa (x) (hx : x ∈ ball (0:E) ρ) : a x ≠ 0 := ne_of_gt (lp.trans_le (low x hx))
  let f (i : Fin 4) (x : E) := reducedForcing G a H x i
  have sf : ∀ i, ContDiffOn ℝ ord (f i) (ball 0 ρ) :=
    LinearizedGeometry.forcing_smooth isOpen_ball (sg.mono rb) (fun x hx => piv x (rb hx)) sa pa sh
  obtain ⟨u,su,eq,est⟩ := solve f sf
  have compat := (compatible_iff_reduced G u a H (ball 0 t)).mpr fun x hx => funext (eq x hx)
  obtain ⟨sv,sβ,_,actual⟩ := reconstruct_explicit isOpen_ball (sg.mono (tr.trans rb))
    (fun i => (su i).mono tb) (sa.mono tr) (fun x hx => pa x (tr hx)) (fun i j => (sh i j).mono tr)
    (fun x hx => piv x (rb (tr hx))) compat
  refine ⟨fieldVelocity G u a H, scaleVelocity G u a H, sv,sβ,?_,?_⟩
  · intro x hx i j
    rcases le_total i j with ij | ji
    · exact actual x hx i j ij
    · rw [symm x (tr hx) i j,←actual x hx j i ji]
      unfold firstVariation
      rw [real_inner_comm (directional G i x) (directional G j x)]
      ring
  · intro n Q M B q1 mn bn raw scal dat
    have qn := (zero_le_one.trans q1 : 0 ≤ Q)
    have hg := weaker rb raw q1 mn (show 2 ≤ L+2 by omega) (show n+9+2 ≤ n+L+11 by omega)
    have coeff := high n M isOpen_ball G (sg.mono rb) inside a sa low Q q1
      (GuardedJets.mono_bound hg q1 (le_max_right ..))
      (ScaledJets.mono scal le_rfl qn (le_max_right ..))
    let T := forcingCost (n+9) (C n M)
    have fnn : 0 ≤ T := (cost_nonneg _ (cn n M)).1
    have fb (i : Fin 4) : Bound (ball 0 ρ) (f i) (n+9) Q (T*B) :=
      forcing isOpen_ball (sg.mono rb) (fun x hx => piv x (rb hx)) sa pa q1 (cn n M) bn coeff
        (fun j k => ⟨sh j k,dat j k⟩) i
    have level (s : ℕ) (hs : s ≤ n+9) (i : Fin 4) : JetsOn (ball 0 ρ) (f i) s (T*B*Q^s) :=
      ScaledJets.plain (ScaledJets.mono (fb i).jets hs qn le_rfl) q1 (mul_nonneg fnn bn)
    have flo (i : Fin 4) (x : E) (hx : x ∈ ball 0 ρ) : ‖f i x‖ ≤ T*B := by
      simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using (fb i).jets 0 (Nat.zero_le _) x hx
    let A := 3*total K n M*T*B*Q^8
    have an : 0 ≤ A := by have h := tn n M; dsimp only [A]; positivity
    have aux (i : Fin 4) : Bound (ball 0 t) (u i) (n+1) Q A := by
      refine ⟨(su i).mono tb,?_⟩
      intro j hj x hx
      have g := weaker (Subset.rfl : ball (0:E) R ⊆ _) raw q1 mn (show L ≤ L+2 by omega)
        (show j+8+L ≤ n+L+11 by omega)
      have cap := est j Q M (T*B) (T*B*Q^8) (T*B*Q^(j+8)) q1 mn g (mul_nonneg fnn bn)
        (by positivity) (by positivity) flo (level 8 (by omega)) (level (j+8) (by omega)) i j le_rfl x (tb hx)
      have kj : K j M ≤ total K n M := Finset.single_le_sum (fun j _ => kn j M)
        (Finset.mem_range.mpr (by omega))
      apply cap.trans
      calc
        _ = K j M*(3*T*B*Q^8*Q^j) := by rw [pow_add]; ring
        _ ≤ total K n M*(3*T*B*Q^8*Q^j) := mul_le_mul_of_nonneg_right kj (by positivity)
        _ = A*Q^j := by dsimp [A]; ring
    have dh (i j : Fin 4) : Bound (ball 0 t) (fun x => H x i j) n Q B :=
      ⟨(sh i j).mono tr,fun k hk x hx => dat i j k (by omega) x (tr hx)⟩
    have pair := velocity_bounds isOpen_ball (sg.mono (tr.trans rb)) (fun x hx => piv x (rb (tr hx)))
      (sa.mono tr) (fun x hx => pa x (tr hx)) q1 (cn n M) an bn (small_caps coeff tr (by omega)) dh aux
    have cost : reconstructionCost n (C n M)*(A*Q+B) ≤ D n M*B*Q^9 := by
      have small : B ≤ B*Q^9 := le_mul_of_one_le_right bn (one_le_pow₀ q1)
      calc
        _ ≤ reconstructionCost n (C n M)*(A*Q+B*Q^9) :=
          mul_le_mul_of_nonneg_left (add_le_add_left small _) (cost_nonneg _ (cn n M)).2
        _ = _ := by dsimp only [A,D,T]; ring
    exact ⟨ScaledJets.mono pair.1.jets le_rfl qn cost,ScaledJets.mono pair.2.jets le_rfl qn cost⟩

def Neighborhood (A : E → W) (R ρ t η : ℝ) (k L : ℕ) : Prop :=
  ∀ l > 0, ∃ D : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ D n M) ∧
    ∀ (G : E → W) (a : E → ℝ), ContDiffOn ℝ ord G (ball 0 R) →
      JetsOn (ball 0 R) (G-A) k η → ContDiffOn ℝ ord a (ball 0 ρ) →
      (∀ x ∈ ball 0 ρ, l ≤ a x) → Exact G a R ρ t L D

theorem at_reference {O F sc} (ref : Reference O F sc) :
    ∃ (R ρ t η : ℝ) (k L : ℕ), 0 < R ∧ 0 < ρ ∧ ρ ≤ R ∧ 0 < t ∧ t ≤ ρ ∧ 0 < η ∧
      closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧ Neighborhood (inChart F) R ρ t η k L := by
  obtain ⟨R,b,η,k,L,hR,_,hp,dom,inverse⟩ := GuardedRightInverse.at_reference ref
  obtain ⟨ρ,ε,hr,rR,he,S,cs,reg,range⟩ := seed_range ref hR dom
  obtain ⟨t,ht,small,K,kn,win⟩ := inverse ρ hr rR
  refine ⟨R,ρ,t,min η ε,max k 2,L,hR,hr,rR,ht,small.trans (min_le_right ..),lt_min hp he,dom,?_⟩
  intro l lp
  obtain ⟨D,dn,run⟩ := from_reduced (L := L) rR small S cs reg lp K kn
  refine ⟨D,dn,?_⟩
  intro G a sg diff sa ap
  have raw : JetsOn (ball (0:E) R) (G-inChart F) k η :=
    fun j hj x hx => (diff j (hj.trans (le_max_left ..)) x hx).trans (min_le_left ..)
  have low : JetsOn (ball (0:E) R) (G-inChart F) 2 ε :=
    fun j hj x hx => (diff j (hj.trans (le_max_right ..)) x hx).trans (min_le_right ..)
  obtain ⟨piv,full⟩ := win G sg raw
  exact run G sg (range G sg low) piv full a sa ap

theorem constructed : ∃ O F sc, Reference O F sc ∧
    ∃ (R ρ t η : ℝ) (k L : ℕ), 0 < R ∧ 0 < ρ ∧ ρ ≤ R ∧ 0 < t ∧ t ≤ ρ ∧ 0 < η ∧
      closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧ Neighborhood (inChart F) R ρ t η k L := by
  obtain ⟨O,F,sc,ref⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,sc,ref,at_reference ref⟩

end
end Conformal49.MetricExactWindow
