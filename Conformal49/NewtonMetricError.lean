import Conformal49.MetricExactWindow
import Schlafli.FourMetricRemainder

/-! Estimates for one step of the actual metric map. The error after a
smoothed correction is exactly the linear response to its discarded tail
minus an explicitly quadratic remainder. -/
namespace Conformal49.NewtonMetricError
open Set Filter Metric PhysicalJetBounds MetricRowBounds
open Schlafli.FourDimReconstruction
open scoped ContDiff Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000

variable {U : Set E} {n : ℕ} {Q M D Z : ℝ}

theorem first_direction (uo : IsOpen U) {f : E → W} (sf : ContDiffOn ℝ ∞ f U)
    (q1 : 1 ≤ Q) (mn : 0 ≤ M) (guard : GuardedJets.On U f 1 (n+1) Q M) (i : Fin 4) :
    Bound U (directional f i) n Q M := by
  let L := ContinuousLinearMap.apply ℝ W (axis i)
  have ax : ‖axis i‖ ≤ 1 := by simp [axis,Pi.norm_single]
  have opn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun T => (T.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ax T.opNorm_nonneg).trans_eq (mul_comm _ _))
  have ds := sf.fderiv_of_isOpen uo (m := (∞ : WithTop ℕ∞)) (by simp)
  have b : ScaledJets.On U (fderiv ℝ f) n Q M := by
    intro j jn x hx
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [Nat.succ_sub_one] using guard (j+1) (Nat.succ_le_succ jn) x hx
  exact ⟨Schlafli.DirectionalJetWords.dir_smooth uo sf _,ScaledJets.mono (ScaledJets.post uo ds L b)
    le_rfl (zero_le_one.trans q1) (mul_le_of_le_one_left mn opn)⟩

private theorem inner_b {f g : E → W} (uo : IsOpen U) (q1 : 1 ≤ Q) (mn : 0 ≤ M) (dn : 0 ≤ D)
    (hf : Bound U f n Q M) (hg : Bound U g n Q D) :
    Bound U (fun x => ⟪f x,g x⟫_ℝ) n Q (2^n*M*D) := by
  have qn := zero_le_one.trans q1
  have e := ScaledJets.bilinear uo (innerSL ℝ (E := W)) hf.smooth hg.smooth qn mn dn hf.jets hg.jets
  have scale : 0 ≤ 2^n*M*D := by positivity
  refine ⟨hf.smooth.inner ℝ hg.smooth,ScaledJets.mono e le_rfl qn ?_⟩
  calc
    _ = ‖innerSL ℝ (E := W)‖*(2^n*M*D) := by ring
    _ ≤ _ := mul_le_of_le_one_left scale (norm_innerSL_le ℝ)

def productCost (n : ℕ) : ℝ := (2^n)^2
theorem productCost_nonneg (n : ℕ) : 0 ≤ productCost n := sq_nonneg _

theorem entry (uo : IsOpen U) {F : E → W} {a : E → ℝ} (q1 : 1 ≤ Q) (mn : 0 ≤ M)
    (ha : Bound U a n Q M) (df : ∀ i, Bound U (directional F i) n Q M) (i j : Fin 4) :
    Bound U (fun x => metricEntry F a x i j) n Q (productCost n*M^3) := by
  have p := ha.mul (inner_b uo q1 mn mn (df i) (df j)) uo (zero_le_one.trans q1) mn (by positivity)
  convert p using 1; dsimp [productCost]; ring

theorem linear (uo : IsOpen U) {F V : E → W} {a b : E → ℝ} (q1 : 1 ≤ Q) (mn : 0 ≤ M) (dn : 0 ≤ D)
    (ha : Bound U a n Q M) (hb : Bound U b n Q D) (df : ∀ i, Bound U (directional F i) n Q M)
    (dv : ∀ i, Bound U (directional V i) n Q D) (i j : Fin 4) :
    Bound U (fun x => firstVariation F V a b x i j) n Q (3*productCost n*M^2*D) := by
  have g := hb.mul (inner_b uo q1 mn mn (df i) (df j)) uo (zero_le_one.trans q1) dn (by positivity)
  have p := inner_b uo q1 mn dn (df i) (dv j)
  have q := inner_b uo q1 mn dn (df j) (dv i)
  have s := ha.mul (p.add q uo) uo (zero_le_one.trans q1) mn (by positivity)
  have h := g.add s uo
  convert h using 1; dsimp [productCost]; ring

theorem quadratic (uo : IsOpen U) {F V : E → W} {a b : E → ℝ} (q1 : 1 ≤ Q) (mn : 0 ≤ M) (dn : 0 ≤ D)
    (ha : Bound U a n Q M) (hb : Bound U b n Q D) (df : ∀ i, Bound U (directional F i) n Q M)
    (dv : ∀ i, Bound U (directional V i) n Q D) (i j : Fin 4) :
    Bound U (fun x => metricRemainder F V a b x i j) n Q (productCost n*(3*M+D)*D^2) := by
  have qn := zero_le_one.trans q1
  have u := (ha.add hb uo).mul (inner_b uo q1 dn dn (dv i) (dv j)) uo qn (add_nonneg mn dn) (by positivity)
  have p := inner_b uo q1 mn dn (df i) (dv j)
  have q := inner_b uo q1 mn dn (df j) (dv i)
  have s := hb.mul (p.add q uo) uo qn dn (by positivity)
  have h := u.add s uo
  convert h using 1; dsimp [productCost]; ring

theorem linear_add {F V T : E → W} {a b z : E → ℝ} {x : E}
    (v : DifferentiableAt ℝ V x) (t : DifferentiableAt ℝ T x) (i j : Fin 4) :
    firstVariation F (V+T) a (b+z) x i j =
      firstVariation F V a b x i j+firstVariation F T a z x i j := by
  have dir (k : Fin 4) : directional (V+T) k x = directional V k x + directional T k x := by
    change fderiv ℝ (fun y => V y+T y) x _ = _
    rw [fderiv_add v t]; rfl
  simp only [firstVariation,dir,Pi.add_apply,inner_add_right]
  ring

theorem after_step (uo : IsOpen U) {F V T : E → W} {a b z g : E → ℝ} (q1 : 1 ≤ Q)
    (mn : 0 ≤ M) (dn : 0 ≤ D) (zn : 0 ≤ Z) (sf : ContDiffOn ℝ ∞ F U)
    (sv : ContDiffOn ℝ ∞ V U) (st : ContDiffOn ℝ ∞ T U)
    (ha : Bound U a n Q M) (hb : Bound U b n Q D) (hz : Bound U z n Q Z)
    (df : ∀ i, Bound U (directional F i) n Q M) (dv : ∀ i, Bound U (directional V i) n Q D)
    (dt : ∀ i, Bound U (directional T i) n Q Z) (i j : Fin 4)
    (exact : ∀ x ∈ U, firstVariation F (V+T) a (b+z) x i j = g x-metricEntry F a x i j) :
    ScaledJets.On U (fun x => g x-metricEntry (F+V) (a+b) x i j) n Q
      (3*productCost n*M^2*Z+productCost n*(3*M+D)*D^2) := by
  have p := linear uo q1 mn zn ha hz df dt i j
  have r := quadratic uo q1 mn dn ha hb df dv i j
  have cn := productCost_nonneg n
  have bnd := (p.sub r uo q1 (by positivity) (by positivity)).jets
  have same : EqOn (fun x => g x-metricEntry (F+V) (a+b) x i j)
      (fun x => firstVariation F T a z x i j-metricRemainder F V a b x i j) U := by
    intro x hx
    have v := (sv.contDiffAt (uo.mem_nhds hx)).differentiableAt (show 1 ≤ ord by simp [ord])
    have l := exact x hx
    rw [linear_add v ((st.contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp))] at l
    change g x-metricEntry (F+V) (a+b) x i j = firstVariation F T a z x i j-metricRemainder F V a b x i j
    rw [metricEntry_add F V a b x i j ((sf.contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp)) v]
    linarith only [l]
  intro k hk x hx
  have eqn := iteratedFDerivWithin_congr (𝕜 := ℝ) same hx k
  simp only [iteratedFDerivWithin_of_isOpen _ uo hx] at eqn
  exact (congrArg norm eqn).le.trans (bnd k hk x hx)

end
end Conformal49.NewtonMetricError
