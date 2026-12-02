import Conformal49.NewtonPacket

/-! Joint spectral truncation of the ten components of a genuine solution
of the linearized metric equation. Its exact splitting holds on a common
physical ball, and both the low-frequency size and high-frequency tail have
homogeneous bounds in the size of that solution. -/
namespace Conformal49.NewtonRawFilter
open Set Filter Metric TorusFourier NewtonSpectrum NewtonSynthesis NewtonPacket
open PhysicalJetBounds MetricRowBounds Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

structure Raw (b : ℝ) where
  v : E → W
  a : E → ℝ
  sv : ContDiffOn ℝ ∞ v (ball 0 b)
  sa : ContDiffOn ℝ ∞ a (ball 0 b)

def component (i : Fin 10) : W×ℝ →L[ℝ] ℝ :=
  Fin.lastCases (ContinuousLinearMap.snd ℝ W ℝ)
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) j).comp
      ((EuclideanSpace.equiv (Fin 9) ℝ).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ W ℝ))) i

def overhead : ℝ := 1+∑ i, ‖component i‖
theorem overhead_pos : 0 < overhead := by
  have z := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 10))) (fun i _ => norm_nonneg (component i))
  unfold overhead; linarith
private theorem cmp (i : Fin 10) : ‖component i‖ ≤ overhead := by
  have z := Finset.single_le_sum (f := fun j => ‖component j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  unfold overhead; linarith

def value {b : ℝ} (v : Raw b) (i : Fin 10) (x : E) := component i (v.v x,v.a x)
theorem smooth {b : ℝ} (v : Raw b) (i : Fin 10) : ContDiffOn ℝ ∞ (value v i) (ball 0 b) :=
  (component i).contDiff.comp_contDiffOn (v.sv.prodMk v.sa)

private theorem component_jets {b : ℝ} (v : Raw b) {j : ℕ} {A : ℝ} (an : 0 ≤ A)
    (m : JetsOn (ball 0 b) v.v j A) (a : JetsOn (ball 0 b) v.a j A) (i : Fin 10) :
    JetsOn (ball 0 b) (value v i) j (overhead*A) := by
  have pair := FiniteJetTuples.pair isOpen_ball v.sv v.sa j an m a
  rw [max_self] at pair
  intro k hk x hx
  change ‖iteratedFDeriv ℝ k ((component i) ∘ fun y => (v.v y,v.a y)) x‖ ≤ _
  rw [(component i).iteratedFDeriv_comp_left ((v.sv.prodMk v.sa).contDiffAt (isOpen_ball.mem_nhds hx))
    (WithTop.coe_le_coe.mpr le_top)]
  exact ((component i).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul (cmp i) (pair k hk x hx) (norm_nonneg _) overhead_pos.le)

variable {b : ℝ} (d : BallChart.Chart 0 b)
def low (v : Raw b) (T : ℝ) (t1 : 1 ≤ T) : Packet where
  c := fun i => keep T (NewtonChartSmoothing.modes d (value v i) (smooth v i))
  rapid := fun i => (decomposition (NewtonChartSmoothing.field d _ (smooth v i))
    (NewtonChartSmoothing.regular d _ (smooth v i)) t1).1

def high (v : Raw b) (T : ℝ) (t1 : 1 ≤ T) : Packet where
  c := fun i => drop T (NewtonChartSmoothing.modes d (value v i) (smooth v i))
  rapid := fun i => (decomposition (NewtonChartSmoothing.field d _ (smooth v i))
    (NewtonChartSmoothing.regular d _ (smooth v i)) t1).2.1

theorem limited_low (v : Raw b) {T : ℝ} (t1 : 1 ≤ T) : limited (low d v T t1) T := by
  intro i k h
  simp [low,keep,not_le.mpr h]

private theorem decode (y : W) (a : ℝ) : velocityMap (fun i => component i (y,a)) = y := by
  ext j
  change component j.castSucc (y,a) = y j
  simp only [component,Fin.lastCases_castSucc]
  rfl

theorem split {r : ℝ} (hc : ∀ x ∈ ball 0 r, d.pos (descend x) = x) (v : Raw b) {T : ℝ} (t1 : 1 ≤ T) :
    EqOn (field (low d v T t1)+field (high d v T t1)) v.v (ball 0 r) ∧
    EqOn (factor (low d v T t1)+factor (high d v T t1)) v.a (ball 0 r) := by
  have both (x : E) (hx : x ∈ ball 0 r) : tuple (low d v T t1) x+tuple (high d v T t1) x =
      fun i => component i (v.v x,v.a x) := by
    funext i
    exact (NewtonChartSmoothing.split_on d hc _ (smooth v i) t1).2.2 hx
  constructor
  · intro x hx
    change velocityMap _+velocityMap _ = _
    rw [←map_add,both x hx,decode]
  · intro x hx
    change tuple (low d v T t1) x (Fin.last 9)+tuple (high d v T t1) x (Fin.last 9) = _
    have atlast := congrFun (both x hx) (Fin.last 9)
    simpa only [Pi.add_apply,component,Fin.lastCases_last] using atlast

def lowCost : ℝ := 10*overhead*FiniteDepthSummation.latticeMass
theorem lowCost_nonneg : 0 ≤ lowCost := by
  unfold lowCost; exact mul_nonneg (mul_nonneg (by norm_num) overhead_pos.le) FiniteDepthSummation.latticeMass_nonneg

theorem low_size (v : Raw b) {T A : ℝ} (t1 : 1 ≤ T) (an : 0 ≤ A)
    (vf : JetsOn (ball 0 b) v.v 0 A) (af : JetsOn (ball 0 b) v.a 0 A) (s : ℕ) :
    size (low d v T t1) s ≤ lowCost*A*T^(s+8) := by
  have cap (i) (x : E) (hx : x ∈ ball 0 b) : ‖value v i x‖ ≤ overhead*A := by
    simpa only [norm_iteratedFDeriv_zero] using component_jets v an vf af i 0 le_rfl x hx
  have e := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10))) (fun i _ =>
    (NewtonChartSmoothing.low d _ (smooth v i) t1 (mul_nonneg overhead_pos.le an) (cap i) s).1)
  exact e.trans_eq (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [lowCost]; ring)

theorem tail (n m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Raw b) {T H : ℝ}, ∀ (t1 : 1 ≤ T),
    0 ≤ H → JetsOn (ball 0 b) v.v (n+m+8) H → JetsOn (ball 0 b) v.a (n+m+8) H →
      JetsOn univ (field (high d v T t1)) n (C*H/T^m) ∧
      JetsOn univ (factor (high d v T t1)) n (C*H/T^m) := by
  choose D dn bd using fun j => NewtonChartSmoothing.high d j m
  let S := ∑ j ∈ Finset.range (n+1), D j
  have sn : 0 ≤ S := Finset.sum_nonneg (fun j _ => dn j)
  let C := (1+‖velocityMap‖)*S*overhead
  have vn := velocityMap.opNorm_nonneg
  have on := overhead_pos.le
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro v T H t1 hn vf af
  have tp := pow_pos (zero_lt_one.trans_le t1) m
  let B := S*(overhead*H)/T^m
  have bn : 0 ≤ B := div_nonneg (mul_nonneg sn (mul_nonneg on hn)) tp.le
  have each (i : Fin 10) : JetsOn univ (fun x => tuple (high d v T t1) x i) n B := by
    intro j jn x _
    have cap := component_jets v hn (lower_order vf (show j+m+8 ≤ n+m+8 by omega))
      (lower_order af (show j+m+8 ≤ n+m+8 by omega)) i
    have dc : D j ≤ S := Finset.single_le_sum (fun a _ => dn a) (Finset.mem_range.mpr (by omega))
    exact (bd j _ (smooth v i) t1 (mul_nonneg on hn) cap x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dc (mul_nonneg on hn)) tp.le)
  have sr (i : Fin 10) := NewtonSynthesis.smooth ((high d v T t1).rapid i)
  have cb := FiniteJetTuples.tuple isOpen_univ _ (fun i => (sr i).contDiffOn) n bn each
  have bound : (1+‖velocityMap‖)*B = C*H/T^m := by dsimp [B,C]; ring
  rw [←bound]
  constructor
  · intro j jn x _
    change ‖iteratedFDeriv ℝ j (velocityMap ∘ tuple (high d v T t1)) x‖ ≤ _
    have st : ContDiff ℝ ∞ (tuple (high d v T t1)) := contDiff_pi.mpr sr
    rw [velocityMap.iteratedFDeriv_comp_left st.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    exact (velocityMap.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul (by linarith : ‖velocityMap‖ ≤ 1+‖velocityMap‖) (cb j jn x (mem_univ _))
        (norm_nonneg _) (by positivity))
  · intro j jn x hx
    exact (each (Fin.last 9) j jn x hx).trans (le_mul_of_one_le_left bn (by linarith))

end
end Conformal49.NewtonRawFilter
