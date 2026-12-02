import Conformal49.FormalCauchy

/-! Convolution formula and the change from logarithm to positive conformal
factor in the ten Cauchy equations. -/
namespace Conformal49.FormalCauchy
noncomputable section
open CKNormalForm (I A Y time spatial)

theorem accel_eq_two_derivatives (U : History) (n : ℕ) (x : X) (i : Fin 10) :
    accel U n x i = dTime (dTime (fun m => U m i)) n x := by
  simp only [accel, weight, dTime, Nat.cast_add, Nat.cast_one]
  ring

/-- This sum is exactly the Cauchy product M(t) times the second time
derivative. The index of the matrix coefficient runs from zero through n. -/
def convolution (g : MetricSeries) (U : History) (n : ℕ) (x : X) : Fin 10 → ℝ :=
  ∑ j : Fin (n+1), (mat g U j.val x).mulVec (accel U (n-j.val) x)

private theorem convolution_split (g : MetricSeries) (U : History) (n : ℕ) (x : X) :
    convolution g U n x = (mat g U 0 x).mulVec (accel U n x) + tail g U n x := by
  rw [convolution, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  congr 1
  unfold tail
  apply Finset.sum_congr rfl
  intro j _
  rw [show n-(j.val+1) = n-1-j.val by omega]

theorem formal_equations (g : MetricSeries) (u v : Fields) (x : X)
    (hd : (mat g (initial u v) 0 x).det ≠ 0) (n : ℕ) :
    convolution g (coeffs g u v) n x = right g (coeffs g u v) n x :=
  (convolution_split _ _ _ _).trans (all_orders g u v x hd n)

end
end Conformal49.FormalCauchy

namespace Conformal49.FactorTimeEquations
open CKNormalForm
noncomputable section

def b (j : Jet ℝ) := Real.exp (2*j.u)
def b1 (j : Jet ℝ) (i : I) := 2 * b j * j.du i
def b2 (j : Jet ℝ) (i k : I) (uik : ℝ) := b j * (2*uik + 4*j.du i*j.du k)

/-- The two usual product rules recover the original scaled metric jets. -/
theorem metric_first (j : Jet ℝ) (i k v : I) :
    b1 j v * j.g i k + b j * j.dg i k v = h1 j i k v := by
  unfold b1 b h1
  ring

theorem metric_second (j : Jet ℝ) (i k v w : I) (uvw : ℝ) :
    b2 j v w uvw * j.g i k + b1 j v * j.dg i k w +
      b1 j w * j.dg i k v + b j * j.ddg i k v w = h2 j i k v w uvw := by
  unfold b2 b1 b h2
  ring

/-- Spatial right hand side of the factor-coordinate system; it contains
the two prescribed g_tt and g_t terms of (bg)_tt after b_tt is isolated. -/
def spatialRhs (j : Jet ℝ) (a d : A) :=
  let i := spatial a
  let k := spatial d
  (∑ l, j.ddF a time l * j.ddF d time l) +
    (h2 j k time i time (j.ddu a time) + h2 j i time k time (j.ddu d time) -
      (b j * j.ddg i k time time + 2*b1 j time*j.dg i k time) -
      h2 j time time i k (j.ddu a k)) / 2

/-- The lower six row residuals are invariant, also at nonzero log-velocity.
The first four rows keep the same spatial columns and the same metric first
derivatives. -/
theorem spatial_residual (j : Jet ℝ) (a d : A) (utt s : ℝ) :
    s + j.g (spatial a) (spatial d)/2 * b2 j time time utt - spatialRhs j a d =
    s + h j (spatial a) (spatial d) * utt - secondRhs j a d 0 := by
  unfold spatialRhs secondRhs h
  dsimp only
  unfold h2 b2 b1 b
  ring

/-- The scalar-column rescaling is always invertible, and the two pure
accelerations determine each other. -/
theorem scalar_equivalence (j : Jet ℝ) (s : ℝ) :
    ∃! v : ℝ, b2 j time time v = s := by
  have hp : b j ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨(s / b j - 4*j.du time*j.du time)/2, ?_, ?_⟩
  · unfold b2
    field_simp
    ring
  · intro y hy
    unfold b2 at hy
    field_simp
    linear_combination hy

end
end Conformal49.FactorTimeEquations
