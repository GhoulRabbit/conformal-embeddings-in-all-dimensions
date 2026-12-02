import Conformal49.FiniteTransportDefect
import Conformal49.CommonExactCore

/-! Every nearby immersion in a bounded finite-order set has an exact
right solver on the same positive-radius ball. The order needed to pick
the ball is finite and selected before the immersion or input bound. -/
namespace Conformal49.UniformTransportCore
open Set Filter Metric Matrix Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open BackgroundChartFamily FiniteFamilyBounds FiniteTransportDefect ModeAtlas FixedInverseBounds
open ReferenceRays (PhaseSpace)
open ReferenceFourOriginal (Reference)
open ReferenceOperator (inChart splitChart)
open FieldJetBounds (fourthData)
open PhysicalJetBounds (JetsOn)
open scoped Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 700000
attribute [local irreducible] pivot

private def profile (χ : E → ℝ) (v : E) (q : PhaseSpace) : E := χ q.1 • v

private theorem initial_jets {ι : Type} (B : Budget ι) (d : ℝ) (χ : E → ℝ)
    (sc : ContDiff ℝ ord χ) (v : E) : Estimates B (CommonTransportGeometry.initial d) (fun _ => profile χ v) := by
  have sm : ContDiff ℝ ord (profile χ v) := (sc.comp contDiff_fst).smul contDiff_const
  let K := closedBall (0:E) d ×ˢ closedBall (0:E) (5/4)
  have compact : IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  refine ⟨fun _ => sm.contDiffOn,?_⟩
  intro n
  obtain ⟨A,an,cap⟩ := FiniteModelFamily.compact_jets univ isOpen_univ _ sm.contDiffOn K compact (subset_univ _) n
  exact ⟨0,fun _ _ => ⟨A,an,fun _ _ k hk x hx => cap _ ⟨ball_subset_closedBall hx.1,ball_subset_closedBall hx.2⟩ k hk⟩⟩

private theorem basis_bounds {ι : Type} {R T d b : ℝ} {G : ι → E → W} (a : Family G R T d b)
    (χ : E → ℝ) (sc : ContDiff ℝ ord χ) (n : ℕ) :
    Uniform (input (ball (0:E) R) G) (fun i A => ∀ j : Fin 4, Bound (a.object i).solver (profile χ (unitVector j)) T n A) := by
  let B := input (ball (0:E) R) G
  have each (j : Fin 4) := FiniteTransportDefect.uniform a (initial_jets B d χ sc (unitVector j)) n
  choose k cost using each
  let L := Finset.univ.sup k
  refine ⟨L,?_⟩
  intro M mn
  choose A an cap using fun j => cost j M mn
  let D := ∑ j, A j
  refine ⟨D,Finset.sum_nonneg (fun j _ => an j),?_⟩
  intro i fit j q line r hr c
  have lj : k j ≤ L := Finset.le_sup (f := k) (Finset.mem_univ j)
  have aj : A j ≤ D := Finset.single_le_sum (fun j _ => an j) (Finset.mem_univ j)
  exact (cap j i (B.lower i lj fit) q line r hr c).trans (div_le_div_of_nonneg_right aj (by positivity))

theorem atlas_bounds {O F sc} (ref : Reference O F sc) (n : ℕ) :
    ∃ (R ε k : ℝ) (L : ℕ), 0 < R ∧ 0 < ε ∧ 0 < k ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ M ≥ 0, ∃ A ≥ 0, ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        JetsOn (ball (0:E) R) G L M → (∀ x ∈ ball (0:E) R, (pivot G x).det ≠ 0) ∧
        ∃ u : Atlas (ball 0 R) G 0 PeriodicParametrix.Sphere, u.inner = k ∧
        ∀ ν (η : PeriodicParametrix.Sphere) r, 1 ≤ r → ∀ c x, x ∈ ball (0:E) u.inner →
          ‖u.defectAt (unitVector ν) n η r c x‖ ≤ A/r^(n+1) := by
  obtain ⟨R,ε,T,d,b,hR,he,hT,hd,hb,bd,dom,⟨a⟩⟩ := BackgroundChartFamily.at_reference ref
  obtain ⟨χ,k,sχ,hk,kb,one,off⟩ := ModeAtlas.choose_cutoff (0:E) hb
  obtain ⟨L,cost⟩ := basis_bounds a χ sχ n
  refine ⟨R,ε,k,L,hR,he,hk,dom,?_⟩
  intro M mn
  obtain ⟨A,an,bound⟩ := cost M mn
  refine ⟨A,an,?_⟩
  intro G sg close jets
  let i : Eligible (inChart F) R ε := ⟨G,sg,close⟩
  let data : UniformReferencePhase.TransportData G R T d b := a.object i
  obtain ⟨u,ut,ur,ui,uc,same⟩ := CommonModeAtlas.atlas_with_error data sg hT hd bd hk kb χ sχ one off
  refine ⟨data.pivot_ne,u,ui,?_⟩
  intro ν η r hr c x hx
  have line (s : ℝ) (hs : s ∈ uIcc 0 T) : (s,(x,(η:E))) ∈ data.solver.domain := by
    rw [uIcc_of_le hT.le] at hs
    have xb := mem_ball_zero_iff.mp hx
    rw [ui] at xb
    have freq := mem_sphere_zero_iff_norm.mp η.2
    apply data.tube_sub
    exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,
      mem_ball_zero_iff.mpr (by change ‖x‖ < 3*d/4; linarith),
      mem_ball_zero_iff.mpr (by change ‖(η:E)‖ < 5/4; linarith)⟩
  have prof : u.profile (unitVector ν) = profile χ (unitVector ν) := by
    funext z
    simp only [Atlas.profile,profile,uc]
  rw [u.defectAt_of_common data.solver same,prof,ut]
  exact bound i jets ν (x,(η:E)) line r hr c

theorem at_reference {O F sc} (ref : Reference O F sc) :
    ∃ (R ε k : ℝ) (L : ℕ), 0 < R ∧ 0 < ε ∧ 0 < k ∧ closedBall (0:E) R ⊆ splitChart ⁻¹' O ∧
      ∀ M ≥ 0, ∀ ρ > 0, ∃ t > 0, t ≤ min k ρ ∧
      ∀ G : E → W, ContDiffOn ℝ ord G (ball (0:E) R) →
        (∀ x ∈ ball (0:E) R, dist (fourthData G x) (fourthData (inChart F) x) < ε) →
        JetsOn (ball (0:E) R) G L M → (∀ x ∈ ball (0:E) R, (pivot G x).det ≠ 0) ∧ ExactOn G 0 k ρ t := by
  obtain ⟨R,ε,k,L,hR,he,hk,dom,atlas⟩ := atlas_bounds ref 7
  refine ⟨R,ε,k,L,hR,he,hk,dom,?_⟩
  intro M mn ρ hρ
  obtain ⟨A,_,bound⟩ := atlas M mn
  obtain ⟨t,ht,tr,common⟩ := CommonExactCore.for_atlases (0:E) hk hρ A
  refine ⟨t,ht,tr,?_⟩
  intro G sg close jets
  obtain ⟨piv,u,ui,bd⟩ := bound G sg close jets
  exact ⟨piv,common u ui isOpen_ball sg piv bd⟩

end
end Conformal49.UniformTransportCore
