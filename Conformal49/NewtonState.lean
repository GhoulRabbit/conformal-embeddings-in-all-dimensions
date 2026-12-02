import Conformal49.NewtonFrame

/-! The measured residual and the actual one-step correction. A single
choice of the exact right inverse serves all derivative orders; frequency
truncation is applied only after this choice. -/
namespace Conformal49.NewtonState
open Set Filter Metric PhysicalJetBounds MetricRowBounds NewtonPacket NewtonFrame
open Schlafli.FourDimReconstruction
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000

structure Target (s : Frame) where
  g : Tensor
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (ball 0 s.ρ)
  symm : ∀ x ∈ ball 0 s.ρ, ∀ i j, g x i j = g x j i

def dataBounds (s : Frame) (g : Target s) (A : ℕ → ℝ) :=
  ∀ n i j, JetsOn (ball 0 s.ρ) (fun x => g.g x i j) n (A n)

def residual (s : Frame) (g : Target s) (p : Packet) (i j : Fin 4) (x : E) :=
  g.g x i j-metricEntry (background s p) (weight s p) x i j

def window (s : Frame) (n : ℕ) : Set E := ball 0 (NewtonLocalForcing.radius s.c n)
theorem in_source (s : Frame) (n : ℕ) : window s n ⊆ ball 0 s.ρ :=
  ball_subset_ball (((NewtonLocalForcing.radii s.cpos n).2.2.1.trans s.balls.1).trans s.balls.2.1)
theorem in_core (s : Frame) (n : ℕ) : window s n ⊆ ball 0 (2*s.c) :=
  ball_subset_ball (NewtonLocalForcing.radii s.cpos n).2.2.1

theorem residual_smooth (s : Frame) (g : Target s) (p : Packet) (i j) :
    ContDiffOn ℝ ∞ (residual s g p i j) (ball 0 s.ρ) := by
  have f := (s.sf.add (field_smooth p).contDiffOn).mono (ball_subset_ball s.balls.2.2)
  have a := (s.sa.add (factor_smooth p).contDiffOn).mono (ball_subset_ball s.balls.2.2)
  have deriv (l) : ContDiffOn ℝ ∞ (directional (background s p) l) (ball 0 s.ρ) :=
    Schlafli.DirectionalJetWords.dir_smooth isOpen_ball f _
  exact (g.smooth i j).sub (a.mul ((deriv i).inner ℝ (deriv j)))

def values (s : Frame) (g : Target s) (p : Packet) (n : ℕ) : Set ℝ :=
  insert 0 {z | ∃ (i j : Fin 4) (k : ℕ), k ≤ 9 ∧ ∃ x ∈ window s n,
    z = ‖iteratedFDeriv ℝ k (residual s g p i j) x‖}
def error (s : Frame) (g : Target s) (p : Packet) (n : ℕ) := max 0 (sSup (values s g p n))
theorem error_nn (s : Frame) (g : Target s) (p : Packet) (n : ℕ) : 0 ≤ error s g p n := le_max_left ..
private theorem values_le {s : Frame} {g : Target s} {p : Packet} {n : ℕ} {B : ℝ} (bn : 0 ≤ B)
    (cap : ∀ i j, JetsOn (window s n) (residual s g p i j) 9 B) : B ∈ upperBounds (values s g p n) := by
  rintro z (rfl | ⟨i,j,k,hk,x,hx,rfl⟩)
  · exact bn
  · exact cap i j k hk x hx

theorem error_le {s : Frame} {g : Target s} {p : Packet} {n : ℕ} {B : ℝ} (bn : 0 ≤ B)
    (cap : ∀ i j, JetsOn (window s n) (residual s g p i j) 9 B) : error s g p n ≤ B :=
  max_le bn (csSup_le ⟨0,Or.inl rfl⟩ (values_le bn cap))

theorem measured {s : Frame} {g : Target s} {p : Packet} {n : ℕ} {B : ℝ} (bn : 0 ≤ B)
    (cap : ∀ i j, JetsOn (window s n) (residual s g p i j) 9 B) (i j : Fin 4) :
    JetsOn (window s n) (residual s g p i j) 9 (error s g p n) := by
  intro k hk x hx
  exact (le_csSup ⟨B,values_le bn cap⟩ (show _ ∈ values s g p n from Or.inr ⟨i,j,k,hk,x,hx,rfl⟩)).trans
    (le_max_right ..)

def forcing (s : Frame) (g : Target s) (p : Packet) (n : ℕ) : Tensor :=
  fun x i j => NewtonLocalForcing.localize s.c n (residual s g p i j) x

def specification (s : Frame) (g : Target s) (p : Packet) (n : ℕ) (raw : NewtonRawFilter.Raw s.t) : Prop :=
  (∀ x ∈ ball 0 s.t, ∀ i j, firstVariation (background s p) raw.v (weight s p) raw.a x i j =
    forcing s g p n x i j) ∧ ∀ j Q M B, 1 ≤ Q → 0 ≤ M → 0 ≤ B →
    GuardedJets.On (ball 0 s.R) (background s p) (s.L+2) (j+s.L+11) Q M →
    ScaledJets.On (ball 0 s.ρ) (weight s p) (j+9) Q M →
    (∀ i h, ScaledJets.On (ball 0 s.ρ) (fun x => forcing s g p n x i h) (j+9) Q B) →
      ScaledJets.On (ball 0 s.t) raw.v j Q (s.K j M*B*Q^9) ∧
      ScaledJets.On (ball 0 s.t) raw.a j Q (s.K j M*B*Q^9)

def raw (s : Frame) (g : Target s) (p : Packet) (n : ℕ) : NewtonRawFilter.Raw s.t := by
  classical
  exact if h : ∃ v, specification s g p n v then Classical.choose h
    else ⟨fun _ => 0,fun _ => 0,contDiffOn_const,contDiffOn_const⟩

theorem correct (s : Frame) (g : Target s) (p : Packet) (n : ℕ) {P : ℝ} (p1 : 1 ≤ P)
    (bp : limited p P) (good : size p (level s) < tolerance s) : specification s g p n (raw s g p n) := by
  have sy : ∀ x ∈ ball 0 s.ρ, ∀ i j, forcing s g p n x i j = forcing s g p n x j i := by
    intro x hx i j
    simp only [forcing,NewtonLocalForcing.localize,residual,metricEntry,g.symm x hx i j,
      real_inner_comm (directional (background s p) i x) (directional (background s p) j x)]
  obtain ⟨v,a,sv,sa,eqn,est⟩ := admissible s p p1 bp good (forcing s g p n)
    (fun i j => NewtonLocalForcing.regular (residual_smooth s g p i j)) sy
  have ex : ∃ v, specification s g p n v := ⟨⟨v,a,sv,sa⟩,eqn,est⟩
  simp only [raw,dif_pos ex]
  exact Classical.choose_spec ex

def increment (s : Frame) (g : Target s) (p : Packet) (n : ℕ) (T : ℝ) (t1 : 1 ≤ T) : Packet :=
  NewtonRawFilter.low s.chart (raw s g p n) T t1
def discarded (s : Frame) (g : Target s) (p : Packet) (n : ℕ) (T : ℝ) (t1 : 1 ≤ T) : Packet :=
  NewtonRawFilter.high s.chart (raw s g p n) T t1

theorem exact_split (s : Frame) (g : Target s) (p : Packet) (n : ℕ) {P T : ℝ}
    (p1 : 1 ≤ P) (t1 : 1 ≤ T) (bp : limited p P) (good : size p (level s) < tolerance s)
    (x : E) (hx : x ∈ window s (n+1)) (i j : Fin 4) :
    let v := increment s g p n T t1
    let z := discarded s g p n T t1
    firstVariation (background s p) (field v+field z) (weight s p) (factor v+factor z) x i j =
      residual s g p i j x := by
  let v := increment s g p n T t1
  let z := discarded s g p n T t1
  have h := NewtonRawFilter.split s.chart s.coord (raw s g p n) t1
  have xc := in_core s (n+1) hx
  have eqD := (h.1.eventuallyEq_of_mem (isOpen_ball.mem_nhds xc)).fderiv_eq (𝕜 := ℝ)
  have eqv (k : Fin 4) : directional (field v+field z) k x = directional (raw s g p n).v k x :=
    congrArg (fun T : E →L[ℝ] W => T (axis k)) eqD
  change firstVariation (background s p) (field v+field z) (weight s p) (factor v+factor z) x i j = _
  simp only [firstVariation,eqv,show (factor v+factor z) x = (raw s g p n).a x from h.2 xc]
  apply ((correct s g p n p1 bp good).1 x (ball_subset_ball s.balls.1 xc) i j).trans
  exact NewtonLocalForcing.inside s.cpos n (residual s g p i j) hx

end
end Conformal49.NewtonState
