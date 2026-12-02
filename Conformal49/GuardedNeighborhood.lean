import Conformal49.GuardedAtlas
import Conformal49.FiniteDepthNeighborhood

/-! One family of atlases on a fixed physical ball. Its normalized fields
and residuals satisfy joint estimates for every smoothing scale and
Fourier radius, with input derivative loss independent of output order. -/
namespace Conformal49.GuardedAtlas
open Set Filter Metric Matrix GuardedFamilies BackgroundChartFamily PeriodicParametrix ModeAtlas
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability HamiltonFamily
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open ReferenceRays (PhaseSpace)
open OscillatoryEstimates
open scoped ContDiff Topology Interval
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

def PacketBounds {Ω : Set E} {G : E → W} {x₀ : E} (u : Atlas Ω G x₀ Sphere)
    (N n : ℕ) (Q C : ℝ) : Prop :=
  ∀ s ≤ n, ∀ (v j : Fin 4) (η : Sphere) (r : ℝ), 1 ≤ r → ∀ x ∈ ball x₀ u.inner,
    ‖iteratedFDeriv ℝ s (u.profileAt (unitVector v) N η r j) x‖ ≤ C*(Q+r)^s ∧
    ‖iteratedFDeriv ℝ s (u.defectAt (unitVector v) N η r j) x‖ ≤ C*(Q+r)^s/r^(N+1)

def Neighborhood (A : E → W) (R ε b : ℝ) (N L : ℕ) : Prop :=
  ∃ u : (i : Eligible A R ε) → Atlas (ball 0 R) i.1 0 Sphere,
    (∀ i, (u i).inner = b ∧ ∀ x ∈ ball 0 R, (pivot i.1 x).det ≠ 0) ∧
    ∀ n M, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Eligible A R ε) (Q : ℝ), 1 ≤ Q →
      GuardedJets.On (ball (0:E) R) i.1 L (n+L) Q M → PacketBounds (u i) N n Q C

theorem at_reference {O F sc} (ref : Reference O F sc) (N : ℕ) :
    ∃ (R ε k : ℝ) (L : ℕ), 0 < R ∧ 0 < ε ∧ 0 < k ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      Neighborhood (inChart F) R ε k N L := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,dom,⟨a⟩⟩ := BackgroundChartFamily.at_reference ref
  obtain ⟨χ,k,sχ,hk,kb,one,off⟩ := ModeAtlas.choose_cutoff (0:E) hb
  choose u ut ur ui uc err pr using fun i : Eligible (inChart F) R ε =>
    CommonModeAtlas.atlas_with_packets (a.object i) (a.smooth i) hT hd bd hk kb χ sχ one off
  obtain ⟨L,cost⟩ := basis a hT χ sχ N
  refine ⟨R,ε,k,L,hR,he,hk,dom,u,fun i => ⟨ui i,(a.object i).pivot_ne⟩,?_⟩
  intro n M mn
  obtain ⟨C,cn,cap⟩ := cost n M mn
  refine ⟨C,cn,?_⟩
  intro i Q q1 raw s hs v j η r hr x hx
  let B := input (ball (0:E) R) (fun i : Eligible (inChart F) R ε => i.1)
  let D := region d
  have do' : IsOpen D := isOpen_ball.prod isOpen_ball
  have line (i : Eligible (inChart F) R ε) (q : PhaseSpace) (hq : q ∈ D) (t : ℝ) (ht : t ∈ uIcc 0 T) :
      (t,q) ∈ a.terminal i := by
    rw [uIcc_of_le hT.le] at ht
    exact (a.object i).tube_sub ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hq⟩
  have positions (q : PhaseSpace) (hq : q ∈ D) : q.1 ∈ ball (0:E) R :=
    Metric.ball_subset_ball (by linarith [a.room,a.d_pos]) hq.1
  let f := starting χ (unitVector v)
  let solver := (a.object i).solver
  have jf := initial_jets B d χ sχ (unitVector v)
  have fp : ContDiffOn ℝ ord (FieldOrder.profile solver f T N j r) D :=
    (GuardedPackets.profiles a jf do' line positions N j).smooth i r hr
  have res := (GuardedPackets.residuals a jf N j).time_integral a.terminal_open (fun _ => do') line
  have ep : ContDiffOn ℝ ord (fun z => ModeField.error solver f T (frequency r) N z j) D :=
    (res.smooth i r hr).div_const _
  have prof : (u i).profile (unitVector v) = f := by funext z; simp only [Atlas.profile,f,starting,uc i]
  have fieldEq : (u i).profileAt (unitVector v) N η r j = fun x => FieldOrder.profile solver f T N j r (x,(η:E)) := by
    funext x
    rw [(u i).profileAt_of_common solver (pr i),prof,ut i]
  have errEq : (u i).defectAt (unitVector v) N η r j = fun x => ModeField.error solver f T (frequency r) N (x,(η:E)) j := by
    funext x
    rw [(u i).defectAt_of_common solver (err i),prof,ut i]
  have inside : (x,(η:E)) ∈ D := by
    rw [ui i] at hx
    exact ⟨Metric.ball_subset_ball (by linarith) hx,mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp η.2]; norm_num)⟩
  have pair := cap i Q q1 raw v j r hr s hs _ inside
  rw [fieldEq,errEq]
  exact ⟨(SliceJets.bound do' fp s inside).trans pair.1,(SliceJets.bound do' ep s inside).trans pair.2⟩

theorem constructed (N : ℕ) : ∃ O F sc, Reference O F sc ∧
    ∃ (R ε k : ℝ) (L : ℕ), 0 < R ∧ 0 < ε ∧ 0 < k ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      Neighborhood (inChart F) R ε k N L := by
  obtain ⟨O,F,sc,ref⟩ := ReferenceFourOriginal.reference_unconditional
  exact ⟨O,F,sc,ref,at_reference ref N⟩

end
end Conformal49.GuardedAtlas
