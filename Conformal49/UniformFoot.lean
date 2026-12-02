import Conformal49.UniformFlow

/-! On a time strip specified only by the Lipschitz constant, the position
projection admits a single smooth inverse for every terminal position and
initial frequency. The distance travelled has a quadratic error bound. -/
namespace Conformal49.UniformFoot
open Set Filter UniformFlow
open scoped Topology ContDiff NNReal
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Param (E : Type) := ℝ × (E × E)
def domain (K : ℝ) : Set (Param E) := {z | |z.1| * K < 1/4}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem isOpen_domain (K : ℝ) : IsOpen (domain (E := E) K) :=
  isOpen_lt (continuous_fst.abs.mul continuous_const) continuous_const

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem domain_time {K : ℝ} {z : Param E} (hz : z ∈ domain K) : |z.1| * K < 1/2 :=
  hz.trans (by norm_num)

variable {f : E × E → E × E} {K : ℝ} (a : Family f K)

def offset (t : ℝ) (y η : E) := (a.flow (t,(y,η))).1 - y

omit [CompleteSpace E] in
theorem offset_bound {z : Param E} (hz : z ∈ domain K) (y v : E) :
    ‖offset a z.1 y z.2.2 - offset a z.1 v z.2.2‖ ≤ (2*|z.1| * K)*‖y-v‖ := by
  let s := (y,z.2.2)
  let q := (v,z.2.2)
  have variation := a.variation z.1 (domain_time hz) s q
  have same : ‖s-q‖ = ‖y-v‖ := by
    change max ‖y-v‖ ‖z.2.2-z.2.2‖ = _
    simp
  rw [same] at variation
  exact (norm_fst_le ((a.flow (z.1,s)-s)-(a.flow (z.1,q)-q))).trans variation

structure Inverse (a : Family f K) where
  foot : Param E → E
  smooth : ContDiffOn ℝ ∞ foot (domain K)
  reaches : ∀ z ∈ domain K, (a.flow (z.1,(foot z,z.2.2))).1 = z.2.1
  unique : ∀ z ∈ domain K, ∀ y, (a.flow (z.1,(y,z.2.2))).1 = z.2.1 → y = foot z

theorem exists_inverse : Nonempty (Inverse a) := by
  let A (w : Param E × E) := w.1.2.1-offset a w.1.1 w.2 w.1.2.2
  let b (w : Param E × E) := (w.1.1,(w.2,w.1.2.2))
  have bs : ContDiff ℝ ∞ b := (contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.prodMk ((contDiff_snd.comp contDiff_snd).comp contDiff_fst))
  have bs_in : MapsTo b (domain K ×ˢ (univ : Set E)) (strip K) := fun w hw => domain_time hw.1
  have fs := a.smooth.comp bs.contDiffOn bs_in
  have As : ContDiffOn ℝ ∞ A (domain K ×ˢ (univ : Set E)) :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn).sub
      ((contDiff_fst.comp_contDiffOn fs).sub contDiffOn_snd)
  have ctr (z : Param E) (hz : z ∈ domain K) : ContractingWith (1/2:ℝ≥0) (fun v => A (z,v)) := by
    refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul (fun v y => ?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    have diff : A (z,v)-A (z,y) = -(offset a z.1 v z.2.2 - offset a z.1 y z.2.2) := by unfold A; abel
    rw [diff,norm_neg]
    have bound : 2*|z.1| * K ≤ 1/2 := by
      change |z.1| * K < 1/4 at hz
      linarith only [hz]
    exact (offset_bound a hz v y).trans (mul_le_mul_of_nonneg_right (by simpa using bound) (norm_nonneg _))
  obtain ⟨u,su,fix⟩ := SmoothContraction.exists_smooth (isOpen_domain K) As ctr
  refine ⟨⟨u,su,?_,?_⟩⟩
  · intro z hz
    have eqn := fix z hz
    change z.2.1 - ((a.flow (z.1,(u z,z.2.2))).1-u z) = u z at eqn
    calc
      _ = u z + ((a.flow (z.1,(u z,z.2.2))).1-u z) := by abel
      _ = z.2.1 := (sub_eq_iff_eq_add.mp eqn).symm
  · intro z hz y reaches
    apply (ctr z hz).fixedPoint_unique' _ (fix z hz)
    change z.2.1 - ((a.flow (z.1,(y,z.2.2))).1-y) = y
    rw [reaches]
    abel

namespace Inverse
variable {a} (c : Inverse a)
omit [CompleteSpace E]

theorem initial (x η : E) : c.foot (0,(x,η)) = x := by
  apply Eq.symm
  apply c.unique _ (by simp [domain])
  rw [a.initial]

theorem displacement (M : ℝ) (hM : 0 ≤ M) (speed : ∀ q, ‖f q‖ ≤ M)
    {z : Param E} (hz : z ∈ domain K) : ‖z.2.1 - c.foot z‖ ≤ |z.1| * M := by
  let q := (c.foot z,z.2.2)
  have same := c.reaches z hz
  have step := a.displacement M hM speed (z.1,q) (domain_time hz)
  have projected := (norm_fst_le (a.flow (z.1,q)-q)).trans step
  change ‖(a.flow (z.1,(c.foot z,z.2.2))).1 - c.foot z‖ ≤ _ at projected
  rwa [same] at projected

theorem first_order_error (M : ℝ) (hM : 0 ≤ M) (speed : ∀ q, ‖f q‖ ≤ M)
    {z : Param E} (hz : z ∈ domain K) :
    ‖(z.2.1 - c.foot z)-z.1 • (f (c.foot z,z.2.2)).1‖ ≤ (|z.1| * K) * (|z.1| * M) := by
  let q := (c.foot z,z.2.2)
  have bound := a.linear_error M hM speed (z.1,q) (domain_time hz)
  have projected := (norm_fst_le ((a.flow (z.1,q)-q)-z.1 • f q)).trans bound
  change ‖((a.flow (z.1,(c.foot z,z.2.2))).1-c.foot z)-z.1 • (f (c.foot z,z.2.2)).1‖ ≤ _ at projected
  rwa [c.reaches z hz] at projected

/-- Uniform escape from a physical ball follows from speed and acceleration
bounds. No choice of a coordinate of the velocity is needed. -/
theorem escape (M : ℝ) (hM : 0 ≤ M) (speed : ∀ q, ‖f q‖ ≤ M)
    {z : Param E} (hz : z ∈ domain K) {v r : ℝ} {x₀ : E}
    (moves : v ≤ ‖(f (c.foot z,z.2.2)).1‖)
    (travel : 2*r < |z.1| * v - (|z.1| * K) * (|z.1| * M))
    (terminal : z.2.1 ∈ Metric.closedBall x₀ r) :
    c.foot z ∉ Metric.closedBall x₀ r := by
  intro start
  let b : E := z.1 • (f (c.foot z,z.2.2)).1
  have low : |z.1| * v ≤ ‖b‖ := by
    rw [show ‖b‖ = |z.1| * ‖(f (c.foot z,z.2.2)).1‖ from norm_smul _ _]
    exact mul_le_mul_of_nonneg_left moves (abs_nonneg _)
  have sep : ‖z.2.1 - c.foot z‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ x₀).trans (by linarith [Metric.mem_closedBall.mp terminal,Metric.mem_closedBall.mp start])
  have high := norm_sub_le (z.2.1-c.foot z) ((z.2.1-c.foot z)-b)
  rw [sub_sub_cancel] at high
  linarith [c.first_order_error M hM speed hz]

end Inverse
end
end Conformal49.UniformFoot
