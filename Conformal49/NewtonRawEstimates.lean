import Conformal49.NewtonState

/-! Uniform estimates on the selected, unsmoothed solution of the linearized
equation. The low norm is proportional to the measured current residual;
the high norms grow with the preceding frequency, before the next cutoff
has been selected. -/
namespace Conformal49.NewtonRawEstimates
open Set Filter Metric PhysicalJetBounds MetricRowBounds NewtonPacket NewtonFrame NewtonState
open Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 950000
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem relax {U V : Set E} {f : E → Y} {d k j n : ℕ} {P A : ℝ}
    (cap : GuardedJets.On U f d n P A) (sub : V ⊆ U) (kd : k ≤ d) (jn : j ≤ n)
    (p1 : 1 ≤ P) (an : 0 ≤ A) : GuardedJets.On V f k j P A := fun i h x hx =>
  (cap i (h.trans jn) x (sub hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1 (Nat.sub_le_sub_left kd i)) an)

theorem scaled {U V : Set E} {f : E → Y} {d j n : ℕ} {P A : ℝ}
    (cap : GuardedJets.On U f d n P A) (sub : V ⊆ U) (jn : j ≤ n)
    (p1 : 1 ≤ P) (an : 0 ≤ A) : ScaledJets.On V f j P A := by
  have z := relax cap sub (Nat.zero_le d) jn p1 an
  simpa only [GuardedJets.On,ScaledJets.On,Nat.sub_zero] using z

theorem plain {U V : Set E} {f : E → Y} {d j n : ℕ} {P A : ℝ}
    (cap : GuardedJets.On U f d n P A) (sub : V ⊆ U) (jd : j ≤ d) (jn : j ≤ n) :
    JetsOn V f j A := by
  intro i hi x hx
  simpa only [Nat.sub_eq_zero_of_le (hi.trans jd),pow_zero,mul_one] using cap i (hi.trans jn) x (sub hx)

theorem from_plain {U : Set E} {f : E → Y} {j : ℕ} {P A : ℝ}
    (p1 : 1 ≤ P) (an : 0 ≤ A) (cap : JetsOn U f j A) : ScaledJets.On U f j P A :=
  fun i hi x hx => (cap i hi x hx).trans (le_mul_of_one_le_right an (one_le_pow₀ p1))

def residualCost (s : Frame) (A : ℕ → ℝ) (j : ℕ) := A j+NewtonMetricError.productCost j*(bound s (j+1))^3
theorem residualCost_nn (s : Frame) {A : ℕ → ℝ} (an : ∀ j, 0 ≤ A j) (j : ℕ) :
    0 ≤ residualCost s A j := add_nonneg (an _) (mul_nonneg (NewtonMetricError.productCost_nonneg _)
      (pow_nonneg (bound_nn ..) _))

theorem residual_bound (s : Frame) (g : Target s) {A : ℕ → ℝ} (an : ∀ j, 0 ≤ A j) (gb : dataBounds s g A)
    (p : Packet) {P : ℝ} (p1 : 1 ≤ P) (bp : limited p P) (good : size p (level s) < tolerance s)
    (j : ℕ) (i k : Fin 4) :
    ScaledJets.On (ball 0 s.ρ) (residual s g p i k) j P (residualCost s A j) := by
  let M := bound s (j+1)
  have mn : 0 ≤ M := bound_nn .. 
  have sub : ball (0:E) s.ρ ⊆ ball 0 s.R := ball_subset_ball s.balls.2.2
  have bg := backgrounds s p p1 bp good (j+1)
  have sf : ContDiffOn ℝ ∞ (background s p) (ball 0 s.ρ) := (s.sf.add (field_smooth p).contDiffOn).mono sub
  have sa : ContDiffOn ℝ ∞ (weight s p) (ball 0 s.ρ) := (s.sa.add (factor_smooth p).contDiffOn).mono sub
  have dir := NewtonMetricError.first_direction isOpen_ball sf p1 mn
    (relax bg.1 sub (show 1 ≤ level s by unfold level; omega) le_rfl p1 mn)
  have h := NewtonMetricError.entry isOpen_ball p1 mn ⟨sa,scaled bg.2 sub (Nat.le_succ _) p1 mn⟩ dir i k
  exact (Bound.sub (f := fun x => g.g x i k) ⟨g.smooth i k,from_plain p1 (an j) (gb j i k)⟩ h
    isOpen_ball p1 (an j) (mul_nonneg (NewtonMetricError.productCost_nonneg _) (pow_nonneg mn _))).jets

theorem weak (s : Frame) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Target s) (A : ℕ → ℝ), (∀ j, 0 ≤ A j) → dataBounds s g A →
    ∀ (p : Packet) (n : ℕ) (P : ℝ), 1 ≤ P → (NewtonLocalForcing.width s.c n)⁻¹ ≤ P →
    limited p P → size p (level s) < tolerance s →
      JetsOn (ball 0 s.t) (raw s g p n).v 0 (C*P^9*error s g p n) ∧
      JetsOn (ball 0 s.t) (raw s g p n).a 0 (C*P^9*error s g p n) := by
  obtain ⟨H,hn,mask⟩ := NewtonLocalForcing.bounded s.cpos 9
  let M := bound s (0+s.L+11)
  have mn : 0 ≤ M := bound_nn ..
  refine ⟨s.K 0 M*H,mul_nonneg (s.k_nn ..) hn,?_⟩
  intro g A an gb p n P p1 width bp good
  let e := error s g p n
  have en : 0 ≤ e := error_nn ..
  have ec (i k : Fin 4) : JetsOn (window s n) (residual s g p i k) 9 (residualCost s A 9*P^9) := by
    have h := ScaledJets.plain (residual_bound s g an gb p p1 bp good 9 i k) p1 (residualCost_nn s an _)
    exact fun j hj x hx => h j hj x (in_source s n hx)
  have ep := measured (mul_nonneg (residualCost_nn s an _) (pow_nonneg (zero_le_one.trans p1) 9)) ec
  have force (i k : Fin 4) : ScaledJets.On (ball 0 s.ρ) (fun x => forcing s g p n x i k) (0+9) 1 (H*e*P^9) := by
    have jj := mask n _ ((residual_smooth s g p i k).mono (in_source s n)) P e p1 width en
      (from_plain p1 en (ep i k))
    have all := ScaledJets.plain jj p1 (mul_nonneg hn en)
    intro j hj x hx
    simpa only [one_pow,mul_one] using all j hj x (mem_univ _)
  have bg := backgrounds s p p1 bp good (0+s.L+11)
  have gg := plain bg.1 (Subset.rfl) (show 0+s.L+11 ≤ level s by unfold level; omega) le_rfl
  have ss := plain bg.2 (ball_subset_ball s.balls.2.2)
    (show 0+9 ≤ level s by unfold level; omega) (show 0+9 ≤ 0+s.L+11 by omega)
  have qn := zero_le_one.trans p1
  have z := (correct s g p n p1 bp good).2 0 1 M (H*e*P^9) le_rfl mn (by positivity)
    (GuardedJets.one.mpr gg) (from_plain le_rfl mn ss) force
  have f := ScaledJets.plain z.1 le_rfl (show 0 ≤ s.K 0 M*(H*e*P^9)*(1:ℝ)^9 by have h := s.k_nn 0 M; positivity)
  have a := ScaledJets.plain z.2 le_rfl (show 0 ≤ s.K 0 M*(H*e*P^9)*(1:ℝ)^9 by have h := s.k_nn 0 M; positivity)
  have eqn : s.K 0 M*(H*e*P^9)*(1:ℝ)^9*1^0 = (s.K 0 M*H)*P^9*e := by ring
  exact ⟨eqn ▸ f,eqn ▸ a⟩

theorem strong (s : Frame) (A : ℕ → ℝ) (an : ∀ j, 0 ≤ A j) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Target s), dataBounds s g A → ∀ (p : Packet) (n : ℕ) (P : ℝ), 1 ≤ P →
      (NewtonLocalForcing.width s.c n)⁻¹ ≤ P → limited p P → size p (level s) < tolerance s →
      JetsOn (ball 0 s.t) (raw s g p n).v j (C*P^(j+9)) ∧
      JetsOn (ball 0 s.t) (raw s g p n).a j (C*P^(j+9)) := by
  obtain ⟨H,hn,mask⟩ := NewtonLocalForcing.bounded s.cpos (j+9)
  let M := bound s (j+s.L+11)
  let B := H*residualCost s A (j+9)
  have mn : 0 ≤ M := bound_nn ..
  have bn : 0 ≤ B := mul_nonneg hn (residualCost_nn s an _)
  refine ⟨s.K j M*B,mul_nonneg (s.k_nn ..) bn,?_⟩
  intro g gb p n P p1 width bp good
  have force (i k : Fin 4) : ScaledJets.On (ball 0 s.ρ) (fun x => forcing s g p n x i k) (j+9) P B := by
    have e := residual_bound s g an gb p p1 bp good (j+9) i k
    have all := mask n _ ((residual_smooth s g p i k).mono (in_source s n)) P (residualCost s A (j+9)) p1 width
      (residualCost_nn s an _) (fun h hj x hx => e h hj x (in_source s n hx))
    exact fun h hj x _ => all h hj x (mem_univ _)
  have bg := backgrounds s p p1 bp good (j+s.L+11)
  have z := (correct s g p n p1 bp good).2 j P M B p1 mn bn
    (relax bg.1 (Subset.rfl) (show s.L+2 ≤ level s by unfold level; omega) le_rfl p1 mn)
    (scaled bg.2 (ball_subset_ball s.balls.2.2) (by omega) p1 mn) force
  have qn := zero_le_one.trans p1
  have kn := s.k_nn j M
  have v := ScaledJets.plain z.1 p1 (by positivity)
  have a := ScaledJets.plain z.2 p1 (by positivity)
  have eqn : s.K j M*B*P^9*P^j = s.K j M*B*P^(j+9) := by rw [pow_add]; ring
  exact ⟨eqn ▸ v,eqn ▸ a⟩

end
end Conformal49.NewtonRawEstimates
