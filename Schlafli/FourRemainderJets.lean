import Schlafli.FourMetricRemainder
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Local derivative bounds for the actual nonlinear residual, at every integer order. -/
namespace Schlafli.FourDimReconstruction
open scoped InnerProductSpace
noncomputable section

def jetNorm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (U : Set E) (x : E) (f : E → Z) (n : ℕ) : ℝ :=
  ‖iteratedFDerivWithin ℝ n f U x‖

/-- Leibniz's coefficients for the norm of a product of two jets. -/
def jetProduct (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * f k * g (n-k)

private theorem product_inner_bound {U : Set E} (op : IsOpen U) {x : E} (hx : x ∈ U)
    {a : E → ℝ} {f g : E → W} (ha : ContDiffOn ℝ ord a U)
    (hf : ContDiffOn ℝ ord f U) (hg : ContDiffOn ℝ ord g U) (n : ℕ) :
    jetNorm U x (fun y => a y * ⟪f y,g y⟫_ℝ) n ≤
      jetProduct (jetNorm U x a) (jetProduct (jetNorm U x f) (jetNorm U x g)) n := by
  have innerBound (m : ℕ) : jetNorm U x (fun y => ⟪f y,g y⟫_ℝ) m ≤
      jetProduct (jetNorm U x f) (jetNorm U x g) m := by
    exact (innerSL ℝ (E := W)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hf hg op.uniqueDiffOn hx (WithTop.coe_le_coe.mpr le_top) (norm_innerSL_le ℝ)
  refine (norm_iteratedFDerivWithin_mul_le ha (hf.inner ℝ hg) op.uniqueDiffOn hx
    (n:=n) (WithTop.coe_le_coe.mpr le_top)).trans ?_
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (innerBound (n-k))
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

private theorem jet_add_le {U : Set E} (op : IsOpen U) {x : E} (hx : x ∈ U)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ord f U) (hg : ContDiffOn ℝ ord g U) (n : ℕ) :
    jetNorm U x (fun y => f y + g y) n ≤ jetNorm U x f n + jetNorm U x g n := by
  unfold jetNorm
  rw [iteratedFDerivWithin_add_apply' ((hf.of_le (m:=n) (WithTop.coe_le_coe.mpr le_top)) x hx)
    ((hg.of_le (m:=n) (WithTop.coe_le_coe.mpr le_top)) x hx) op.uniqueDiffOn hx]
  exact norm_add_le _ _

/-- On an unchanged open set, every term in the full nth derivative contains
two increments. The derivative orders in each summand add up to n. -/
theorem metricRemainder_jets {U : Set E} (op : IsOpen U) {x : E} (hx : x ∈ U)
    {F V : E → W} {a b : E → ℝ} (hF : ContDiffOn ℝ ord F U) (hV : ContDiffOn ℝ ord V U)
    (ha : ContDiffOn ℝ ord a U) (hb : ContDiffOn ℝ ord b U) (i j : Fin 4) (n : ℕ) :
    jetNorm U x (fun y => metricRemainder F V a b y i j) n ≤
      jetProduct (jetNorm U x (a+b))
        (jetProduct (jetNorm U x (directional V i)) (jetNorm U x (directional V j))) n +
      (jetProduct (jetNorm U x b)
        (jetProduct (jetNorm U x (directional F i)) (jetNorm U x (directional V j))) n +
       jetProduct (jetNorm U x b)
        (jetProduct (jetNorm U x (directional F j)) (jetNorm U x (directional V i))) n) := by
  have ds {T : E → W} (h : ContDiffOn ℝ ord T U) (k : Fin 4) :
      ContDiffOn ℝ ord (directional T k) U :=
    (h.fderiv_of_isOpen op (m:=ord) (by simp [ord])).clm_apply contDiffOn_const
  let A : E → ℝ := fun y => (a+b) y * ⟪directional V i y, directional V j y⟫_ℝ
  let B : E → ℝ := fun y => b y * ⟪directional F i y, directional V j y⟫_ℝ
  let C : E → ℝ := fun y => b y * ⟪directional F j y, directional V i y⟫_ℝ
  have hA : ContDiffOn ℝ ord A U := (ha.add hb).mul ((ds hV i).inner ℝ (ds hV j))
  have hB : ContDiffOn ℝ ord B U := hb.mul ((ds hF i).inner ℝ (ds hV j))
  have hC : ContDiffOn ℝ ord C U := hb.mul ((ds hF j).inner ℝ (ds hV i))
  have eq : (fun y => metricRemainder F V a b y i j) = fun y => A y + (B y + C y) := by
    funext y
    simp only [metricRemainder,A,B,C,Pi.add_apply,mul_add]
  rw [eq]
  refine (jet_add_le op hx hA (hB.add hC) n).trans ?_
  exact add_le_add (product_inner_bound op hx (ha.add hb) (ds hV i) (ds hV j) n)
    ((jet_add_le op hx hB hC n).trans (add_le_add
      (product_inner_bound op hx hb (ds hF i) (ds hV j) n)
      (product_inner_bound op hx hb (ds hF j) (ds hV i) n)))

/-- The post-step residual is bounded by the *actual* unsolved linear defect plus
the nonlinear remainder in every derivative order, even for a smoothed right-hand side. -/
theorem residual_jets_inexact {U : Set E} (op : IsOpen U) {x : E} (hx : x ∈ U)
    {F V : E → W} {a b g e : E → ℝ} (i j : Fin 4) (n : ℕ)
    (hF : ContDiffOn ℝ ord F U) (hV : ContDiffOn ℝ ord V U)
    (ha : ContDiffOn ℝ ord a U) (hb : ContDiffOn ℝ ord b U) (he : ContDiffOn ℝ ord e U)
    (hlin : ∀ y ∈ U, g y - metricEntry F a y i j - firstVariation F V a b y i j = e y) :
    jetNorm U x (fun y => g y - metricEntry (F+V) (a+b) y i j) n ≤
      jetNorm U x e n + (jetProduct (jetNorm U x (a+b))
        (jetProduct (jetNorm U x (directional V i)) (jetNorm U x (directional V j))) n +
      (jetProduct (jetNorm U x b)
        (jetProduct (jetNorm U x (directional F i)) (jetNorm U x (directional V j))) n +
       jetProduct (jetNorm U x b)
        (jetProduct (jetNorm U x (directional F j)) (jetNorm U x (directional V i))) n)) := by
  let R := fun y => metricRemainder F V a b y i j
  have ds {T : E → W} (h : ContDiffOn ℝ ord T U) (k : Fin 4) :
      ContDiffOn ℝ ord (directional T k) U :=
    (h.fderiv_of_isOpen op (m:=ord) (by simp [ord])).clm_apply contDiffOn_const
  have hR : ContDiffOn ℝ ord R U :=
    ((ha.add hb).mul ((ds hV i).inner ℝ (ds hV j))).add
      (hb.mul (((ds hF i).inner ℝ (ds hV j)).add ((ds hF j).inner ℝ (ds hV i))))
  have eq : Set.EqOn (fun y => g y - metricEntry (F+V) (a+b) y i j)
      (fun y => e y + (-R) y) U := by
    intro y hy
    change g y - metricEntry (F+V) (a+b) y i j = e y + (-R) y
    rw [metricEntry_add F V a b y i j
      ((hF.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp [ord]))
      ((hV.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp [ord])), ← hlin y hy]
    simp only [Pi.neg_apply, R]
    ring
  have same := iteratedFDerivWithin_congr (𝕜:=ℝ) eq hx n
  have neg : jetNorm U x (-R) n = jetNorm U x R n := by
    simp only [jetNorm, iteratedFDerivWithin_neg_apply op.uniqueDiffOn hx, norm_neg]
  change ‖iteratedFDerivWithin ℝ n _ U x‖ ≤ _
  rw [same]
  exact (jet_add_le op hx he hR.neg n).trans
    (add_le_add_left (neg.le.trans (metricRemainder_jets op hx hF hV ha hb i j n)) _)

end
end Schlafli.FourDimReconstruction
