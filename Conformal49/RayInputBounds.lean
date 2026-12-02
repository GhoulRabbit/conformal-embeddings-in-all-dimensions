import Conformal49.HamiltonFieldJets
import Conformal49.FootFamilyJets
import Conformal49.UniformHamiltonChart

/-! The actual characteristic ray and inverse position are bounded by
derivatives of the varying geometric embedding, with a fixed common chart. -/
namespace Conformal49.RayInputBounds
open Set Filter Metric Schlafli.FourDimReconstruction PhysicalJetBounds UniformHamiltonChart
open ReferenceFlow (ThirdJet thirdJet)
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open HamiltonFamily (TimePhase)
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

def Controls (R T d : ℝ) (G : E → W) (ray : TimePhase → PhaseSpace) (foot : TimePhase → E)
    (H : ℕ → ℝ → ℝ) : Prop :=
  ∀ n M, 0 ≤ M → JetsOn (ball (0:E) R) G (max 1 n+3) M →
    JetsOn (VolterraSegments.domain T (initialSet d)) ray n (H n M) ∧
      JetsOn (cylinder T d) foot n (H n M)

/-- The constants precede the smoothing scale. The input loses three spatial
derivatives in forming the Hamilton field. -/
def Guarded (R T d : ℝ) (G : E → W) (ray : TimePhase → PhaseSpace) (foot : TimePhase → E)
    (H : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ l n M, 0 ≤ M → ∀ P ≥ 1, GuardedJets.On (ball (0:E) R) G (l+1+3) (max 1 n+3) P M →
    GuardedJets.On (VolterraSegments.domain T (initialSet d)) ray (l+1) n P (H l n M) ∧
    GuardedJets.On (cylinder T d) foot (l+1) n P (H l n M)

theorem Guarded.plain {R T d : ℝ} {G ray foot H} (h : Guarded R T d G ray foot H) :
    Controls R T d G ray foot (H 0) := by
  intro n M mn raw
  obtain ⟨a,b⟩ := h 0 n M mn 1 le_rfl (GuardedJets.one.mpr raw)
  exact ⟨GuardedJets.one.mp a,GuardedJets.one.mp b⟩

theorem choose_guarded (S : Set ThirdJet) (cs : IsCompact S) (reg : ∀ v ∈ S, FieldJetBounds.regular v.1)
    (cut : ℕ → ℝ) (cn : ∀ j, 0 ≤ cut j) (T d : ℝ) :
    ∃ H : ℕ → ℕ → ℝ → ℝ, (∀ l n M, 0 ≤ H l n M) ∧
    ∀ (R : ℝ) (G : E → W), ContDiffOn ℝ ord G (ball 0 R) → (∀ x ∈ ball (0:E) R, thirdJet G x ∈ S) →
    ∀ (f : PhaseSpace → PhaseSpace), ContDiff ℝ ∞ f →
      (∀ n M, 0 ≤ M → JetsOn (UniformCutoff.outer R) (field (energy G)) n M → JetsOn univ f n (cut n*M)) →
      ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) → (∀ t ∈ Ioo (-T) T, |t| * K < 1/4) →
      ∀ (a : UniformFlow.Family f K) (u : UniformFoot.Inverse a), Guarded R T d G a.flow u.foot H := by
  choose J jn geom using fun (l n : ℕ) (M : ℝ) =>
    HamiltonFieldJets.on_compact_guarded S cs reg 4 (l+1) (max 1 n) (max 0 M) (le_max_left ..)
  let S₁ (n : ℕ) := ∑ i ∈ Finset.range (max 1 n+1), cut i
  have sn (n : ℕ) : 0 ≤ S₁ n := Finset.sum_nonneg (fun j _ => cn j)
  let Q (l n : ℕ) (M : ℝ) := S₁ n*J l n M
  have qn (l n : ℕ) (M : ℝ) : 0 ≤ Q l n M := mul_nonneg (sn n) (jn _ _ _)
  let Y := max (max (4*d) (3/2)) (max (2*d) (5/4))
  choose A an flow using fun (l n : ℕ) (M : ℝ) =>
    FlowFamilyJets.on_strip_guarded (E := PhaseSpace) l n T Y (Q l n M) (qn l n M)
  choose B bn foot using fun (l n : ℕ) (M : ℝ) =>
    FootFamilyJets.from_field_guarded (E := E) l n T Y (Q l n M) (qn l n M)
  refine ⟨fun l n M => max (A l n M) (B l n M),fun l n M => (bn l n M).trans (le_max_right ..),?_⟩
  intro R G sG inside f sf realCut K kn lip clock a u l n M mn P p1 jG
  have pn := zero_le_one.trans p1
  have original := geom l n M P p1 _ isOpen_ball G sG inside (GuardedJets.mono_bound jG p1 (le_max_right 0 M))
  have capped (k : ℕ) (hk : k ≤ max 1 n) (x : PhaseSpace) :
      ‖iteratedFDeriv ℝ k f x‖ ≤ Q l n M*P^(k-(l+1)) := by
    have value := GuardedJets.plain original p1 (jn l n M) hk
    have bnd := realCut k _ (mul_nonneg (jn l n M) (pow_nonneg pn _)) value k le_rfl x (mem_univ x)
    have sc : cut k ≤ S₁ n := Finset.single_le_sum (fun j _ => cn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    apply bnd.trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sc (jn l n M)) (pow_nonneg pn _)
  have source : VolterraSegments.domain T (initialSet d) ⊆ UniformFlow.strip K :=
    fun z hz => (clock z.1 hz.1).trans (by norm_num)
  have starting (z : PhaseSpace) (hz : z ∈ initialSet d) : ‖z‖ ≤ Y :=
    (max_le_max (mem_ball_zero_iff.mp hz.1).le (mem_ball_zero_iff.mp hz.2).le).trans (le_max_left ..)
  have ending (z : TimePhase) (hz : z ∈ cylinder T d) : z.1 ∈ Ioo (-T) T ∧ ‖z.2‖ ≤ Y :=
    ⟨hz.1,(max_le_max (mem_ball_zero_iff.mp hz.2.1).le (mem_ball_zero_iff.mp hz.2.2).le).trans (le_max_right ..)⟩
  have ja := flow l n M P p1 f sf capped K kn lip _ (isOpen_ball.prod isOpen_ball) source starting a
  have jb := foot l n M P p1 f sf capped K kn lip clock a u _ (isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)) ending
  exact ⟨GuardedJets.mono_bound ja p1 (le_max_left ..),GuardedJets.mono_bound jb p1 (le_max_right ..)⟩

theorem choose (S : Set ThirdJet) (cs : IsCompact S) (reg : ∀ v ∈ S, FieldJetBounds.regular v.1)
    (cut : ℕ → ℝ) (cn : ∀ j, 0 ≤ cut j) (T d : ℝ) :
    ∃ H : ℕ → ℝ → ℝ, (∀ n M, 0 ≤ H n M) ∧
    ∀ (R : ℝ) (G : E → W), ContDiffOn ℝ ord G (ball 0 R) → (∀ x ∈ ball (0:E) R, thirdJet G x ∈ S) →
    ∀ (f : PhaseSpace → PhaseSpace), ContDiff ℝ ∞ f →
      (∀ n M, 0 ≤ M → JetsOn (UniformCutoff.outer R) (field (energy G)) n M → JetsOn univ f n (cut n*M)) →
      ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) → (∀ t ∈ Ioo (-T) T, |t| * K < 1/4) →
      ∀ (a : UniformFlow.Family f K) (u : UniformFoot.Inverse a), Controls R T d G a.flow u.foot H := by
  obtain ⟨H,hn,run⟩ := choose_guarded S cs reg cut cn T d
  refine ⟨H 0,hn 0,?_⟩
  intro R G sG inside f sf realCut K kn lip clock a u
  exact (run R G sG inside f sf realCut K kn lip clock a u).plain

end
end Conformal49.RayInputBounds
