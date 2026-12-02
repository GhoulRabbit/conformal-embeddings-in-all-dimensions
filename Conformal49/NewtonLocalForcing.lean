import Conformal49.NewtonSpatialMask

/-! Nested physical windows with a common open interior. A forcing term
localized to the next window costs one inverse transition width per spatial
derivative; its estimates require the raw data only on the preceding window. -/
namespace Conformal49.NewtonLocalForcing
open Set Filter Metric TorusFourier ScaledJets PhysicalJetBounds NewtonSpatialMask
open scoped ContDiff Topology
noncomputable section

def radius (c : ℝ) (n : ℕ) := c*(1+(1/2:ℝ)^n)
def width (c : ℝ) (n : ℕ) := c*(1/2:ℝ)^(n+2)
def cutoff (c : ℝ) (n : ℕ) := mask (radius c (n+1)) (width c n)
def localize (c : ℝ) (n : ℕ) (f : X → ℝ) (x : X) := cutoff c n x*f x

theorem radii {c : ℝ} (cp : 0 < c) (n : ℕ) :
    c < radius c (n+1) ∧ radius c (n+1)+width c n < radius c n ∧ radius c n ≤ 2*c ∧
      0 < width c n ∧ (width c n)⁻¹ = 4/c*2^n := by
  have pos : 0 < (1/2:ℝ)^n := by positivity
  have cap : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold radius width
  refine ⟨?_,?_,?_,by positivity,?_⟩
  · rw [pow_succ]; nlinarith [mul_pos cp pos]
  · rw [pow_add (1/2:ℝ) n 2,pow_succ]; nlinarith [mul_pos cp pos]
  · nlinarith [mul_le_mul_of_nonneg_left cap cp.le]
  · simp only [mul_inv_rev,inv_pow,one_div,inv_inv,pow_add]; ring

theorem inside {c : ℝ} (cp : 0 < c) (n : ℕ) (f : X → ℝ) :
    EqOn (localize c n f) f (ball 0 (radius c (n+1))) := by
  intro x hx
  exact (congrArg (fun a : ℝ => a*f x) (one_on (radii cp n).2.2.2.1 (ball_subset_closedBall hx))).trans (one_mul _)

theorem regular {c : ℝ} {n : ℕ} {U : Set X} {f : X → ℝ} (sf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (localize c n f) U := (NewtonSpatialMask.smooth _ _).contDiffOn.mul sf

private theorem locally_zero {c : ℝ} (cp : 0 < c) (n : ℕ) (f : X → ℝ) {x : X}
    (outside : x ∉ ball (0:X) (radius c n)) : localize c n f =ᶠ[𝓝 x] (fun _ => 0) := by
  have rr := radii cp n
  have dist : radius c (n+1)+width c n < dist x 0 :=
    rr.2.1.trans_le (not_lt.mp outside)
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (show x ∈ (closedBall 0 (radius c (n+1)+width c n))ᶜ from not_le.mpr dist)] with y hy
  have e := NewtonSpatialMask.off (cp.le.trans rr.1.le) rr.2.2.2.1 hy
  simp only [localize,cutoff,e,zero_mul]

theorem bounded {c : ℝ} (cp : 0 < c) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (f : X → ℝ), ContDiffOn ℝ ∞ f (ball 0 (radius c n)) →
      ∀ Q A : ℝ, 1 ≤ Q → (width c n)⁻¹ ≤ Q → 0 ≤ A →
        ScaledJets.On (ball 0 (radius c n)) f j Q A →
        ScaledJets.On univ (localize c n f) j Q (C*A) := by
  obtain ⟨D,dn,ub⟩ := NewtonSpatialMask.uniform j
  refine ⟨2^j*D,by positivity,?_⟩
  intro n f sf Q A q1 wq an bd
  have wg := ub (radius c (n+1)) (width c n) (radii cp n).2.2.2.1 Q q1 wq
  have on : ScaledJets.On (ball (0:X) (radius c n)) (cutoff c n) j Q D :=
    fun k hk x _ => wg k hk x (mem_univ _)
  have h := ScaledJets.mul isOpen_ball (NewtonSpatialMask.smooth _ _).contDiffOn sf
    (zero_le_one.trans q1) dn an on bd
  intro k hk x _
  by_cases hx : x ∈ ball 0 (radius c n)
  · exact h k hk x hx
  · have e := locally_zero cp n f hx
    have eu : localize c n f =ᶠ[𝓝[univ] x] (fun _ => 0) := by simpa using e
    have z := eu.iteratedFDerivWithin_eq (𝕜 := ℝ) e.eq_of_nhds k
    simp only [iteratedFDerivWithin_univ] at z
    rw [z]
    have qp := zero_le_one.trans q1
    cases k with
    | zero => simp only [norm_iteratedFDeriv_zero,norm_zero,pow_zero,mul_one]; positivity
    | succ k => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

end
end Conformal49.NewtonLocalForcing
