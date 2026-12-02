import Schlafli.ChosenCorrectionUniform
import Schlafli.ChosenMeasuredSource
import Schlafli.DifferentiatedGalerkinPhysicalWeights

namespace Schlafli.ChosenMeasuredRaw
open Set ParameterVariation ThreeMovingPencil MovingMetricIdentity MovingEvolution PhysicalGalerkin
open ConcreteNewtonStage NewtonTorusSmoothing NewtonStageCoefficientGrowth NewtonSourceProducts
open DifferentiatedGalerkinChartChosen DifferentiatedGalerkinMixedWords DifferentiatedGalerkinPhysicalWeights
open GeometricForcingCoefficients NewtonPointwise PeriodicGeometricExtension
open SeedFourierBallInverse PhysicalNewtonResidual SeeleyNewtonTorus ChosenStageSolver
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500
set_option allowUnsafeReducibility true
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time MovingMetricIdentity.actualJet Matrix.det

structure Frame (η : ℝ) where
  sample : Sample η
  s : ℝ
  S : State
  g : Data
  eqZ : sample.Z = fun x => (actualJet s S.1 S.2.1 x,S.2.2 x)
  hu : ContDiffOn ℝ ∞ S.1 solveBall
  hv : ContDiffOn ℝ ∞ S.2.1 solveBall
  hw : ContDiffOn ℝ ∞ S.2.2 solveBall
  hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) solveBall

private def fromIdx : ((Fin 2 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) → Entry
  | .inl (d,i,j) => .first d i j
  | .inr (i,j) => .lower i j
private theorem entryFinite : Finite Entry := Finite.of_surjective fromIdx (fun z => by
  cases z with
  | first d i j => exact ⟨.inl (d,i,j),rfl⟩
  | lower i j => exact ⟨.inr (i,j),rfl⟩)
local instance : Fintype Entry := @Fintype.ofFinite _ entryFinite

private theorem finite_uniform {α I : Type*} [Fintype α] (P : α → I → ℝ) (A : I→ℝ) (an : ∀ n,0≤A n)
    (h : ∀ i, ∃ C : ℝ,0≤C ∧ ∀ n,P i n≤C*A n) :
    ∃ C : ℝ,0≤C ∧ ∀ i n,P i n≤C*A n := by
  choose C cn b using h
  exact ⟨∑ j,C j,Finset.sum_nonneg (fun j _ => cn j),fun i n =>
    (b i n).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => cn j) (Finset.mem_univ i)) (an n))⟩

private theorem package {I α : Type*} [Fintype α] (h : I→ℝ) (hn : ∀ n,0≤h n)
    (F : α→I→ParameterVariation.T→ℝ) (D : Set ParameterVariation.T) (k : ℕ)
    (bo : ∀ p, Bounds (fun _ : I => (1:ℝ)) h D k (F p)) :
    ∃ C : ℝ,0≤C ∧ ∀ n p l, l≤k → ∀ x∈D,
      ‖iteratedFDeriv ℝ l (F p n) x‖≤C*h n := by
  let V := I × {x // x ∈ D}
  let A := fun v : V => h v.1
  let P := fun (r : α × Fin (k+1)) (v : V) => ‖iteratedFDeriv ℝ (r.2:ℕ) (F r.1 v.1) v.2.1‖
  obtain ⟨C,cn,b⟩ := finite_uniform P A (fun n => hn n.1) (fun r => by
    obtain ⟨c,hc,bd⟩ := (bo r.1).estimate r.2 (by omega)
    exact ⟨c,hc,fun n => by simpa [P,A] using bd n.1 n.2.1 n.2.2⟩)
  exact ⟨C,cn,fun n p l hl x hx => b (p,⟨l,by omega⟩) (n,⟨x,hx⟩)⟩

/-- The right inverse has a scale-independent low norm bound on every
issued geometric stage. All constants precede the metric, radius, error,
starting frequency and iteration index through the universal frame. -/
theorem raw_low : ∃ η : ℝ,0<η ∧ ∀ (M G H : ℝ),0≤M →
    ∃ B : ℝ,0≤B ∧ ∀ p : Frame η, Issued M G H p.s p.S p.g → ∀ q,
    normAt 0 (rawComponent (solve M G H p.s p.S p.g) q) ≤ B*errorNorm 6 p.g := by
  classical
  obtain ⟨η,hη,K,hK,incl,sm,into,_⟩ := uniform_raw
  refine ⟨η,hη,?_⟩
  let O := Metric.ball (0:ParameterVariation.T) 1
  let I := Frame η
  let E := fun p:I => residual p.g
  let h := fun p:I => errorNorm 6 p.g
  have hn (p:I) : 0≤h p := errorNorm_nonneg _ _
  have sub : O⊆NewtonStageCoefficientGrowth.input := Metric.ball_subset_closedBall
  have inner : Metric.closedBall (0:ParameterVariation.T) (1/3)⊆O := Metric.closedBall_subset_ball (by norm_num)
  have ro : solveBall⊆O := Metric.ball_subset_ball (by norm_num)
  have pos (n:I) x (hx : x∈O) : n.sample.Z x∈admiss := incl (into _ x (sub hx))
  have small (f : Bdl→ℝ) (hf : ContDiffOn ℝ ∞ f admiss) (k : ℕ) (hk : k≤5) :
      Bounds (fun _ : I => (1:ℝ)) (fun _ => 1) O k (fun n => f ∘ n.sample.Z) := by
    obtain ⟨B,bn,b⟩ := DifferentiatedGalerkinNewtonGuard.fixed hη.le K hK incl sm into f hf
    exact ⟨fun n => hf.comp (sm _).contDiffOn (fun x hx => pos n x hx),fun j hj =>
      ⟨B,bn,fun n x hx => by simpa using b n.sample j (hj.trans hk) x (sub hx)⟩⟩
  have er (i j) : Bounds (fun _ : I => (1:ℝ)) h O 3 (fun n x => E n x i j) :=
    ChosenMeasuredSource.residual_six (fun n:I => n.g) (fun n => n.hg) O i j
  obtain ⟨off,diag⟩ := GeometricJetForcing.weights admiss
    (fun x hx => (true_guard x hx).1) (fun x hx => (true_guard x hx).2) (fun _ hx => hx.2)
  obtain ⟨A,an,ab⟩ := package (fun _ : I => (1:ℝ)) (fun _ => zero_le_one)
    (fun z n => mat z ∘ n.sample.Z) O 4 (fun z => small _ (mat_smooth z) 4 (by decide))
  obtain ⟨C,cn,cb⟩ := package (fun _ : I => (1:ℝ)) (fun _ => zero_le_one)
    (fun z : Six×Six => fun n => inverse z.1 z.2 ∘ n.sample.Z) O 0
    (fun z => small _ (inverse_smooth _ _) 0 (by decide))
  obtain ⟨L,ln,lb⟩ := package h hn _ O 3 (GeometricForcingBounds.forcing Metric.isOpen_ball
    (fun _ : I => zero_le_one) hn (fun n x => (n.sample.Z x).1) (fun n x => GeometricJetForcing.alpha (n.sample.Z x))
    E (fun i p => small _ (off i p) 3 (by decide)) (fun i p l => small _ (diag i p l) 3 (by decide)) er)
  obtain ⟨D,dn,db⟩ := package h hn _ O 3 (fun i : Fin 3 => (small _ divide_smooth 3 (by decide)).mul
    Metric.isOpen_ball (fun _ => zero_le_one) hn (er i i))
  intro M G H hm
  obtain ⟨B,bn,b⟩ := ChosenComponentNorm.low (G:=G) (H:=H) hm an ln cn dn
  refine ⟨B,bn,fun p issued q => ?_⟩
  let F : ChosenComponentNorm.LowStage M G H A L C D := {
    s := p.s, h := h p, hh := hn p, S := p.S, g := p.g, go := issued
    fixed := by
      intro z j hj x hx
      have t := ab p z j hj x (inner hx)
      rw [p.eqZ,mat_eq,mul_one] at t
      exact t
    forceLow := by
      intro i j hj x hx
      have t := lb p i j hj x (inner hx)
      dsimp only at t
      rw [p.eqZ] at t
      change ‖iteratedFDeriv ℝ j (fun y => RealCauchyRightInverse.source
        (actualJet p.s p.S.1 p.S.2.1 y) (fun i j => E p y i j/(2*(1+p.s*p.S.2.2 y))) i) x‖ ≤ _
      simpa only [GeometricJetForcing.alpha,MovingMetricIdentity.actualJet] using t
    hu := p.hu, hv := p.hv, hw := p.hw, he := fun i => ((er i i).smooth p).mono ro
    pos := by
      intro x hx
      have t := (pos p x (ro hx)).2
      rw [p.eqZ] at t
      simpa only [Set.mem_setOf_eq,MovingMetricIdentity.actualJet] using t
    good := by
      intro x hx
      have t := (true_guard _ (pos p x (ro hx))).1
      simp only [p.eqZ] at t; exact t
    coefLow := by
      intro q r x hx
      have t := cb p (q,r) 0 le_rfl x (ro hx)
      rw [p.eqZ,inverse_eq,mul_one] at t; exact t
    inputLow := by
      intro i x hx
      have t := db p i 0 (by decide) x (ro hx)
      rw [p.eqZ] at t
      change ‖iteratedFDeriv ℝ 0 (fun x => divide (actualJet p.s p.S.1 p.S.2.1 x,p.S.2.2 x)*E p x i i) x‖≤_ at t
      rw [divide_eq] at t
      exact t }
  exact b F q

#print axioms raw_low
end
end Schlafli.ChosenMeasuredRaw
