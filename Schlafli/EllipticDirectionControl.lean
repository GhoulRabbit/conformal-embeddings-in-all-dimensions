import Schlafli.GeometricFourierPencil
import Schlafli.FrequencyGain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Schlafli.EllipticDirectionControl
open ThreeMovingGeometry GeometricFourierPencil FrequencyGain FourierCoupling CutoffCommutator
noncomputable section

/-- The ambient Euclidean norm is the true covector length. -/
private def triple (w : Transverse) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 _).symm ![w.1, w.2, -w.1-w.2]

private theorem radius_norm (w : Transverse) : radius w = ‖triple w‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [triple, radius, ThreeSymbol.lengthSq, Fin.sum_univ_three, Real.norm_eq_abs]

private theorem triple_sub (p q : Transverse) : triple (p-q) = triple p-triple q := by
  ext i
  fin_cases i <;> simp [triple]
  ring

private theorem triple_smul (r : ℝ) (p : Transverse) : triple (r • p) = r • triple p := by
  ext i
  fin_cases i <;> simp [triple, smul_eq_mul]
  ring

private theorem radius_nonneg (w : Transverse) : 0 ≤ radius w := Real.sqrt_nonneg _

theorem norm_le_radius (w : Transverse) : ‖w‖ ≤ radius w := by
  have e : (radius w)^2 = w.1^2+w.2^2+(-w.1-w.2)^2 :=
    Real.sq_sqrt (by unfold ThreeSymbol.lengthSq; positivity)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le <;> apply le_of_sq_le_sq _ (radius_nonneg w) <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_nonneg (-w.1-w.2)]

theorem radius_le_three_norm (w : Transverse) : radius w ≤ 3*‖w‖ := by
  have h₁ : |w.1| ≤ ‖w‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h₂ : |w.2| ≤ ‖w‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h₃ : |-w.1-w.2| ≤ 2*‖w‖ := by
    rw [show -w.1-w.2 = -(w.1+w.2) by ring, abs_neg]
    linarith [abs_add_le w.1 w.2]
  have e : (radius w)^2 = w.1^2+w.2^2+(-w.1-w.2)^2 :=
    Real.sq_sqrt (by unfold ThreeSymbol.lengthSq; positivity)
  have e₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have e₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have e₃ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at e₁ e₂ e₃
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg ‖w‖]

theorem radius_lipschitz (p q : Transverse) : |radius p-radius q| ≤ 3*‖p-q‖ := by
  calc
    _ ≤ ‖triple p-triple q‖ := by simpa only [radius_norm] using abs_norm_sub_norm_le (triple p) (triple q)
    _ = radius (p-q) := by rw [radius_norm, triple_sub]
    _ ≤ _ := radius_le_three_norm _

theorem direction_norm (w : Transverse) : ‖direction w‖ ≤ 1 := by
  have e := unit_direction w
  change ThreeSymbol.lengthSq (direction w).1 (direction w).2 = 1 at e
  simpa [radius, e] using norm_le_radius (direction w)

/-- Includes both possibilities where one of the frequencies is zero. -/
theorem weighted_direction (p q : Transverse) :
    radius p * ‖direction p-direction q‖ ≤ 4*‖p-q‖ := by
  have h : radius p • (direction p-direction q) =
      (p-q)+(radius q-radius p) • direction q := by
    rw [smul_sub, sub_smul, frequency_direction, frequency_direction]
    abel
  calc
    _ = ‖radius p • (direction p-direction q)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg p)]
    _ ≤ ‖p-q‖+‖(radius q-radius p) • direction q‖ := h ▸ norm_add_le _ _
    _ ≤ ‖p-q‖+|radius q-radius p| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) (direction_norm _)) _
    _ ≤ _ := by rw [abs_sub_comm]; linarith [radius_lipschitz p q]

theorem sup_unit_lipschitz (p q : Transverse) (hp : ‖p‖ = 1) :
    ‖direction p-direction q‖ ≤ 4*‖p-q‖ := by
  have h := norm_le_radius p
  rw [hp] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) h).trans (weighted_direction p q)

theorem direction_smul (r : ℝ) (hr : 0 < r) (p : Transverse) :
    direction (r • p) = direction p := by
  by_cases hp : p = 0
  · simp [hp]
  have h : r • p ≠ 0 := smul_ne_zero hr.ne' hp
  have e : radius (r • p) = r*radius p := by
    rw [radius_norm, triple_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ←radius_norm]
  simp only [direction, if_neg hp, if_neg h, e, smul_smul]
  congr 1
  simp [mul_inv_rev, mul_assoc, hr.ne']

@[simp] theorem direction_coord_zero :
    direction (coord 0) = ((Real.sqrt 2)⁻¹, 0) := by simp [coord, direction]

private theorem relax {f : ℝ → ℝ → ℂ} {C D : ℝ} (h : PeriodicFour f C) (hle : C ≤ D) :
    PeriodicFour f D :=
  ⟨h.reg, h.px, h.py, fun x hx y hy => (h.val x hx y hy).trans hle,
    fun y hy x hx => (h.dx y hy x hx).trans hle,
    fun x hx y hy => (h.dy x hx y hy).trans hle⟩

private theorem ellipse_mem_ball {d : Direction} (hd : d ∈ directions) :
    d ∈ Metric.closedBall (0 : Direction) 1 := by
  change ThreeSymbol.lengthSq d.1 d.2 = 1 at hd
  simpa [Metric.mem_closedBall, dist_zero_right, radius, hd] using norm_le_radius d

/-- Bounds for the angular derivative, tested on the entire convex unit
ball of the maximum norm. This allows line segments through frequency zero:
the input is the unnormalized polynomial field, never the normalization map. -/
def AngularBound (v : Direction → ℂ) (L : ℝ) : Prop :=
  ∀ p ∈ Metric.closedBall (0 : Direction) 1, DifferentiableAt ℝ v p ∧ ‖fderiv ℝ v p‖ ≤ L

private theorem angular_diff {v : Direction → ℂ} {L : ℝ} (h : AngularBound v L)
    {p q : Direction} (hp : p ∈ directions) (hq : q ∈ directions) :
    ‖v p-v q‖ ≤ L*‖p-q‖ :=
  (convex_closedBall (0 : Direction) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (h u hu).1) (fun u hu => (h u hu).2) (ellipse_mem_ball hq) (ellipse_mem_ball hp)

/-- The only angular derivatives needed are those of the value and the
two pure fourth spatial derivatives on the unit square. -/
theorem periodic_difference_of_angular_derivatives (f : Direction → ℝ → ℝ → ℂ) (C L : ℝ)
    (reg : ∀ d ∈ directions, PeriodicFour (f d) C)
    (h₀ : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      AngularBound (fun d => f d x y) L)
    (h₁ : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      AngularBound (fun d => iteratedDeriv 4 (fun z => f d z y) x) L)
    (h₂ : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      AngularBound (fun d => iteratedDeriv 4 (f d x) y) L)
    (p q : Direction) (hp : p ∈ directions) (hq : q ∈ directions) :
    PeriodicFour (fun x y => f p x y-f q x y) (L*‖p-q‖) := by
  have rp := reg p hp
  have rq := reg q hq
  refine ⟨rp.reg.sub rq.reg, fun y => (rp.px y).sub (rq.px y),
    fun x => (rp.py x).sub (rq.py x), fun x hx y hy => angular_diff (h₀ x hx y hy) hp hq, ?_, ?_⟩
  · intro y hy x hx
    change ‖iteratedDeriv 4 ((fun z => f p z y)-(fun z => f q z y)) x‖ ≤ _
    have sp : ContDiff ℝ 4 (fun z => f p z y) := rp.reg.comp (contDiff_id.prodMk contDiff_const)
    have sq : ContDiff ℝ 4 (fun z => f q z y) := rq.reg.comp (contDiff_id.prodMk contDiff_const)
    rw [iteratedDeriv_sub sp.contDiffAt sq.contDiffAt]
    exact angular_diff (h₁ x hx y hy) hp hq
  · intro x hx y hy
    change ‖iteratedDeriv 4 (f p x-f q x) y‖ ≤ _
    have sp : ContDiff ℝ 4 (f p x) := rp.reg.comp (contDiff_const.prodMk contDiff_id)
    have sq : ContDiff ℝ 4 (f q x) := rq.reg.comp (contDiff_const.prodMk contDiff_id)
    rw [iteratedDeriv_sub sp.contDiffAt sq.contDiffAt]
    exact angular_diff (h₂ x hx y hy) hp hq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]

/-- Bounds on the geometric ellipse give the Fourier shift estimate on the
entire lattice, including the prescribed zero-frequency value. -/
theorem from_elliptic_fields (B : ι → Op E) (f : ι → Direction → ℝ → ℝ → ℂ)
    (C L : ι → ℝ) (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (reg : ∀ i d, d ∈ directions → PeriodicFour (f i d) (C i))
    (diff : ∀ i d e, d ∈ directions → e ∈ directions →
      PeriodicFour (fun x y => f i d x y - f i e x y) (L i*‖d-e‖)) :
    let v := envelope (∑ i, C i*‖B i‖) (∑ i, (4*L i)*‖B i‖)
    Bounds (fun a k => symbolCoeff B f a (direction (coord k))) v ∧ Summable v := by
  apply from_periodic_fields B (fun i p => f i (direction p)) C (fun i => 4*L i) hc
    (fun i => mul_nonneg (by norm_num) (hl i))
  · exact fun i p => reg i _ (unit_direction p)
  · intro i p hp
    rw [FourierShifts.unit, direction_smul _ (inv_pos.mpr (norm_pos_iff.mpr hp))]
  · intro i p q hp _
    apply relax (diff i _ _ (unit_direction p) (unit_direction q))
    have e := mul_le_mul_of_nonneg_left (sup_unit_lipschitz p q hp) (hl i)
    linarith

#print axioms weighted_direction
#print axioms periodic_difference_of_angular_derivatives
#print axioms from_elliptic_fields

end
end Schlafli.EllipticDirectionControl
