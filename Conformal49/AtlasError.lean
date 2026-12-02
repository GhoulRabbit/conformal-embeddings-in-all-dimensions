import Conformal49.ModeAtlas
import Conformal49.ModeDecay

/-! Every regular frequency direction of a compact family can be solved on a
common ball, with any prescribed inverse power of the radial frequency in the
defect of the original four equations. -/
namespace Conformal49.ModeAtlas.Atlas
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi TransportSolver PreparedWindows OscillatoryEstimates
open ReferenceRays (PhaseSpace)
open scoped Topology Interval ContDiff
noncomputable section
variable {Ω : Set E} {G : E → W} {x₀ : E} {K : Set E} (a : Atlas Ω G x₀ K)
variable (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
include op hg piv

theorem uniform_error (v : E) (n s : ℕ) (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ a.family, ∀ r ≥ 1, ∀ x ∈ Metric.closedBall x₀ (2*a.r),
      ∀ η ∈ Metric.closedBall j.sector.center j.sector.width,
        ‖iteratedFDeriv ℝ s (fun q => ModeField.error j.solver (a.profile v) a.T (frequency r) n q i) (x,η)‖ ≤
          C * r^s / r^(n+1) := by
  classical
  have each (j : Prepared Ω G x₀) (hj : j ∈ a.family) := ModeDecay.error_jets j.solver op hg piv
    (a.profile_smooth v).contDiffOn isOpen_interior
    (fun q hq => (admissible_iff j.solver.openDomain a.T q).1 hq)
    ((isCompact_closedBall x₀ (2*a.r)).prod (isCompact_closedBall j.sector.center j.sector.width))
    (a.cylinder j hj) n s i
  choose M nonneg bound using each
  let C := ∑ k ∈ a.family.attach, M k.1 k.2
  refine ⟨C,Finset.sum_nonneg (fun k _ => nonneg k.1 k.2),?_⟩
  intro j hj r hr x hx η hη
  have leC : M j hj ≤ C := Finset.single_le_sum (f := fun k : {j // j ∈ a.family} => M k.1 k.2)
    (fun k _ => nonneg k.1 k.2) (a.family.mem_attach ⟨j,hj⟩)
  exact (bound j hj r hr (x,η) ⟨hx,hη⟩).trans (by gcongr)

theorem plane_defect (v : E) (c : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ K, ∀ r ≥ 1, ∃ F : Fin 4 → E → ℝ,
      (∀ j, ContDiffOn ℝ ord (F j) (Metric.ball x₀ a.inner)) ∧
      ∀ x ∈ Metric.ball x₀ a.inner, ∀ i : Fin 4,
        |reducedOperator G F x i - (c * oscillation r (η ⬝ᵥ x) * (v i : ℂ)).re| ≤
          ‖c‖ * C / r^(n+1) := by
  classical
  choose M nonneg bound using a.uniform_error op hg piv v n 0
  let C := ∑ i : Fin 4, M i
  refine ⟨C,Finset.sum_nonneg (fun i _ => nonneg i),?_⟩
  intro η hη r hr
  obtain ⟨j,hj,ang⟩ := a.covers η hη
  have nz : frequency r ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_frequency (by linarith)]
    linarith
  obtain ⟨sm,eqn⟩ := a.packet hj op hg piv v nz c n (Metric.ball_subset_closedBall ang)
  refine ⟨_,sm,?_⟩
  intro x hx i
  let e := ModeField.error j.solver (a.profile v) a.T (frequency r) n (x,η) i
  have est : ‖e‖ ≤ M i / r^(n+1) := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using
      bound i j hj r hr x (a.on_ball hx) η (Metric.ball_subset_closedBall ang)
  have mC : M i ≤ C := Finset.single_le_sum (fun k _ => nonneg k) (Finset.mem_univ i)
  rw [eqn x hx i]
  change |(c * (oscillation r (η ⬝ᵥ x) * (v i : ℂ) + e)).re - (c * oscillation r (η ⬝ᵥ x) * (v i : ℂ)).re| ≤ _
  rw [mul_add,← mul_assoc,Complex.add_re,add_sub_cancel_left]
  calc
    _ ≤ ‖c*e‖ := Complex.abs_re_le_norm _
    _ ≤ ‖c‖ * (M i / r^(n+1)) := by rw [norm_mul]; gcongr
    _ ≤ ‖c‖ * C / r^(n+1) := by rw [← mul_div_assoc]; gcongr

end
end Conformal49.ModeAtlas.Atlas
