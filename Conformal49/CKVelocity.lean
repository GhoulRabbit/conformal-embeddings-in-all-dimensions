import Conformal49.CKIntegration
import Conformal49.CKSuperposition
import Conformal49.CKFixedPoint
import Conformal49.CKProlongation

/-! Assemble the analytic input graph for a first-order Cauchy system.
The space and time dilations have different orders so that every nonlinear
argument in coefficient space tends to zero. -/
namespace Conformal49.CKSeries
noncomputable section
open Finset Set Filter
open scoped Topology ContDiff
open CKProlongation (Dom X)
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

abbrev Var (d : ℕ) := Option (Fin d)
abbrev Z (d : ℕ) := Var d → ℝ
abbrev Input (d : ℕ) (W : Type*) := (Dom d × W) × (Fin d → W)

private def mapAtom {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type*} [DecidableEq I]
    (L : E →L[ℝ] F) (i : I) := (singleL i).comp L

private theorem mapAtom_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type*} [DecidableEq I]
    (L : E →L[ℝ] F) (i : I) : ‖mapAtom L i‖ ≤ ‖L‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_singleL (E:=F) i) (norm_nonneg L))

def mapValues {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {I : Type*} [DecidableEq I]
    (L : E →L[ℝ] F) : Seq I E →L[ℝ] Seq I F := extendLinear (mapAtom L) ‖L‖ (mapAtom_bound L)

theorem evaluate_map {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {z : ι → ℝ} (hz : z ∈ region ι) (v : Space ι E) :
    evaluation z (mapValues L v) = L (evaluation z v) := by
  suffices (evaluation z).comp (mapValues L) = L.comp (evaluation z) from DFunLike.congr_fun this v
  apply linear_ext
  intro i w
  change evaluation z (extendLinear _ _ _ (lp.single 1 i w)) = L (evaluation z (lp.single 1 i w))
  rw [extendLinear_single,evaluation_single hz]
  change evaluation z (lp.single 1 i (L w)) = _
  rw [evaluation_single hz,map_smul]

def vecIn : W →L[ℝ] Input d W :=
  (ContinuousLinearMap.inl ℝ (Dom d × W) (Fin d → W)).comp (ContinuousLinearMap.inr ℝ (Dom d) W)
def gradIn (i : Fin d) : W →L[ℝ] Input d W :=
  (ContinuousLinearMap.inr ℝ (Dom d × W) (Fin d → W)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin d => W) i)

def xData : Space (Var d) (Input d W) := ∑ i : Fin d,
  lp.single 1 (axis (some i)) (((Pi.single i 1,0),0),0)
def tData : Space (Var d) (Input d W) := lp.single 1 (axis none) (((0,1),0),0)
def xOp : Space (Var d) W →L[ℝ] Space (Var d) (Input d W) :=
  ∑ i : Fin d, (mapValues (gradIn i)).comp (mixed none (some i))
def tOp : Space (Var d) W →L[ℝ] Space (Var d) (Input d W) :=
  (mapValues vecIn).comp (integrate none)

def args (s : ℝ) (v : Space (Var d) W) : Space (Var d) (Input d W) :=
  scaledArgs xData tData xOp tOp s v

private theorem weight_axis (i : Var d) : weight (axis i) = 1 := by
  have e := weight_step (0 : Index (Var d)) i
  simpa using e

set_option maxHeartbeats 600000 in
theorem evaluate_args {z : Z d} (hz : z ∈ region (Var d)) (s : ℝ) (v : Space (Var d) W) :
    evaluation z (args s v) =
      ((((fun i => s^2 * z (some i)),(s^2)^2 * z none),
          (s^2)^2 • evaluation z (integrate none v)),
        fun i => s^2 • evaluation z (mixed none (some i) v)) := by
  have hx : evaluation z (xData (d:=d) (W:=W)) =
      ((((fun i => z (some i)),0),0),0) := by
    rw [xData,map_sum]
    simp_rw [evaluation_single hz]
    ext i <;> simp [monomial,weight_axis,Pi.single_apply,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,smul_ite,
      mul_ite,eq_comm,ite_smul]
  have ht : evaluation z (tData (d:=d) (W:=W)) = (((0,z none),0),0) := by
    rw [tData,evaluation_single hz]
    simp [monomial,weight_axis]
  have hL : evaluation z (xOp (d:=d) (W:=W) v) =
      (((0,0),0),fun i => evaluation z (mixed none (some i) v)) := by
    rw [xOp,ContinuousLinearMap.sum_apply,map_sum]
    simp_rw [ContinuousLinearMap.comp_apply,evaluate_map _ hz]
    ext i <;> simp [gradIn,Pi.single_apply,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,eq_comm]
  have hM : evaluation z (tOp (d:=d) (W:=W) v) =
      (((0,0),evaluation z (integrate none v)),0) := by
    change evaluation z (mapValues (vecIn (d:=d) (W:=W)) (integrate none v)) = _
    rw [evaluate_map _ hz]
    rfl
  simp only [args,scaledArgs,map_add,map_smul,hx,ht,hL,hM]
  ext i <;> simp

/-- The time velocity is one absolutely summable coefficient sequence. Its sum
on a neighborhood of zero satisfies the scaled, fully nonlinear equation. -/
theorem velocity (N : Input d W → W) (x : X d)
    (hN : AnalyticAt ℝ N (((x,0),0),0)) :
    ∃ s : ℝ, 0 < s ∧ ∃ v : Space (Var d) W,
      ∀ᶠ z : Z d in 𝓝 0, z ∈ region (Var d) ∧ evaluation z v =
        N ((((x + fun i => s^2 * z (some i)),(s^2)^2 * z none),
          (s^2)^2 • evaluation z (integrate none v)),
          fun i => s^2 • evaluation z (mixed none (some i) v)) := by
  let base : Input d W := (((x,0),0),0)
  obtain ⟨P,r,hP⟩ := hN
  let Q := liftSeries (ι:=Var d) P
  have hQ := Q.hasFPowerSeriesOnBall (hP.r_pos.trans_le (hP.r_le.trans (lift_radius P)))
  let O : Set (Space (Var d) (Input d W)) := EMetric.ball 0 P.radius ∩
    evaluation (E:=Input d W) (0:Z d) ⁻¹' EMetric.ball 0 r
  have hO : O ∈ 𝓝 0 := inter_mem (EMetric.ball_mem_nhds _ (hP.r_pos.trans_le hP.r_le))
    ((evaluation (E:=Input d W) (0:Z d)).continuous.continuousAt.preimage_mem_nhds
      (by simpa using EMetric.ball_mem_nhds (0:Input d W) hP.r_pos))
  obtain ⟨s,hs,v,hO',hv⟩ := scaled_fixed_point Q.sum hQ.analyticAt xData tData xOp tOp hO
  let a := args s v
  have ha : a ∈ O := hO'
  have near : ∀ᶠ z : Z d in 𝓝 0, evaluation z a ∈ EMetric.ball 0 r :=
    ((ContinuousLinearMap.apply ℝ (Input d W) a).continuous.continuousAt.comp
      (evaluation_analytic (E:=Input d W) region_zero).continuousAt).preimage_mem_nhds
        (EMetric.isOpen_ball.mem_nhds ha.2)
  refine ⟨s,hs,v,?_⟩
  filter_upwards [region_open.mem_nhds (region_zero (ι:=Var d)),near] with z hz hz'
  refine ⟨hz,?_⟩
  calc
    evaluation z v = evaluation z (Q.sum a) := congrArg (evaluation z) hv
    _ = P.sum (evaluation z a) := evaluate_superpose P hz a ha.1
    _ = N (base + evaluation z a) := (hP.hasSum hz').tsum_eq
    _ = _ := by rw [show a = args s v from rfl,evaluate_args hz]; congr 1; simp [base]

end
end Conformal49.CKSeries
