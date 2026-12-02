import Conformal49.RegularizedModes

/-! Select regularized plane waves while preserving a prescribed low estimate.
A single finite depth controls the zero-derivative defect at every frequency;
the other depths still give rapid decay simultaneously in every derivative. -/
namespace Conformal49.ControlledModes
open Set Filter Metric Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ModeAtlas OscillatoryEstimates RegularizedModes
open scoped Topology ContDiff
noncomputable section

theorem from_finite_depth {Ω : Set E} {G : E → W} {x₀ : E} {K : Set E}
    (a : Atlas Ω G x₀ K) (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) (v : E) (m : ℕ) (A : ℝ)
    (low : ∀ (η : K) r, 1 ≤ r → ∀ i x, x ∈ ball x₀ a.inner →
        ‖a.defectAt v m η r i x‖ ≤ A/r^(m+1)) :
    ∃ u : Modes G x₀ a.inner K v, ∀ η r, 1 ≤ r → ∀ i x, x ∈ ball x₀ a.inner →
        ‖u.defect η r i x‖ ≤ max 1 A/r^(m+1) := by
  classical
  obtain ⟨a₁⟩ := RegularizedModes.build a op hg piv v
  let good (r : ℝ) := ∀ η i x, x ∈ ball x₀ a.inner → ‖a₁.defect η r i x‖ ≤ 1/r^(m+1)
  obtain ⟨L,Lnn,fast⟩ := a₁.defect_jets 0 (m+2)
  have large (r : ℝ) (hr : 1 ≤ r) (hL : L ≤ r) : good r := by
    intro η i x hx
    have rp : 0 < r := by linarith
    have b := fast η r hr i x hx
    rw [norm_iteratedFDeriv_zero] at b
    calc
      _ ≤ L/r^(m+2) := b
      _ ≤ r/r^(m+2) := div_le_div_of_nonneg_right hL (by positivity)
      _ = 1/r^(m+1) := by rw [show m+2 = (m+1)+1 by omega,pow_succ]; field_simp; ring
  let F (η : K) (r : ℝ) := if good r then a₁.field η r else a.profileAt v m η r
  let D (η : K) (r : ℝ) := if good r then a₁.defect η r else a.defectAt v m η r
  refine ⟨⟨F,D,?_,?_,?_,?_⟩,?_⟩
  · intro η r hr i
    by_cases h : good r
    · simpa only [F,D,if_pos h] using a₁.smooth η r hr i
    · simpa only [F,D,if_neg h] using a.smooth_pair op hg piv v m η hr i
  · intro η r hr c x hx i
    by_cases h : good r
    · simpa only [F,D,if_pos h] using a₁.identity η r hr c x hx i
    · simpa only [F,D,if_neg h] using a.packet_identity op hg piv v m η hr c hx i
  · intro s
    obtain ⟨B,bn,bd⟩ := a₁.field_jets s
    obtain ⟨M,mn,md⟩ := a.both_bounds op hg piv v m s
    refine ⟨max B M,bn.trans (le_max_left ..),?_⟩
    intro η r hr i x hx
    have rp : 0 < r := by linarith
    by_cases h : good r
    · simp only [F,if_pos h]
      exact (bd η r hr i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · simp only [F,if_neg h]
      apply ((md η r hr i x hx).1).trans
      exact mul_le_mul (le_max_right ..) (pow_le_pow_right₀ hr (Nat.le_succ s)) (by positivity) (le_trans mn (le_max_right ..))
  · intro s d
    obtain ⟨B,bn,bd⟩ := a₁.defect_jets s d
    obtain ⟨M,mn,md⟩ := a.both_bounds op hg piv v m s
    let R := max 1 L
    let C := max B (M*R^(s+d))
    refine ⟨C,bn.trans (le_max_left ..),?_⟩
    intro η r hr i x hx
    have rp : 0 < r := by linarith
    by_cases h : good r
    · simp only [D,if_pos h]
      exact (bd η r hr i x hx).trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
    · simp only [D,if_neg h]
      have hR : r ≤ R := (lt_of_not_ge (fun hL => h (large r hr hL))).le.trans (le_max_right ..)
      have raw := (md η r hr i x hx).2
      have bd₀ := raw.trans (div_le_self (by positivity) (one_le_pow₀ hr))
      apply (le_div_iff₀ (pow_pos rp d)).mpr
      calc
        _ ≤ (M*r^s)*r^d := mul_le_mul_of_nonneg_right bd₀ (by positivity)
        _ = M*r^(s+d) := by rw [pow_add,mul_assoc]
        _ ≤ M*R^(s+d) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le hR _) mn
        _ ≤ C := le_max_right .. 
  · intro η r hr i x hx
    have rp : 0 < r := by linarith
    change ‖D η r i x‖ ≤ _
    by_cases h : good r
    · simpa only [D,if_pos h] using (h η i x hx).trans (div_le_div_of_nonneg_right (le_max_left 1 A) (by positivity))
    · simpa only [D,if_neg h] using (low η r hr i x hx).trans (div_le_div_of_nonneg_right (le_max_right 1 A) (by positivity))

end
end Conformal49.ControlledModes
