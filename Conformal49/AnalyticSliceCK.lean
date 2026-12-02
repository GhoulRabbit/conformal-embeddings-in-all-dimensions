import Conformal49.CKFirstOrder
import Conformal49.InitialTimeMatrix

/-! The actual first-order Cauchy data from the eight-dimensional slice.
The logarithmic conformal variable multiplies the scalar column by exp(2u₀). -/
namespace Conformal49.CKFirstOrder
noncomputable section
open CKNormalForm (A I rows spatial)
open AnalyticMetricConstraints (Space)
open FormalCauchy (positions velocities keepRow)
open Schlafli.FourDimAnalyticSlice (part sliceMatrix)
open Schlafli.FourDimSeed (slots)
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

def tangentialMetric (g : Metric) (a b : A) (x : Space) : ℝ :=
  g (spatial a) (spatial b) (x,0)

private theorem upper (g : Metric) (q : Args) (a : A) (j : Fin 9) :
    rows (jet g q) (a.castAdd 7) j.castSucc = q.2.1.2.1 a j.castSucc := by
  have ha : (a.castAdd 7).val < 4 := Nat.lt_trans a.isLt (by decide : 3 < 4)
  have hj : j.castSucc.val < 9 := j.isLt
  unfold rows
  rw [dif_pos ha, dif_pos hj]
  change slope q.2.1 a.castSucc j.castSucc = _
  simp only [slope,Fin.lastCases_castSucc]

private theorem lower (g : Metric) (q : Args) (s : Fin 6) (j : Fin 9) :
    rows (jet g q) (Fin.natAdd 4 s) j.castSucc =
      (q.2.2 (slots s).1).2.1 (slots s).2 j.castSucc := by
  simp [rows,jet,slope,spatial,j.isLt]

private theorem scalar (g : Metric) (q : Args) (s : Fin 6) :
    rows (jet g q) (Fin.natAdd 4 s) (Fin.last 9) =
      Real.exp (2*q.2.1.1 9) * g (spatial (slots s).1) (spatial (slots s).2) q.1 := by
  simp [rows,CKNormalForm.h,jet,show ¬ ((9 : Fin 10) : ℕ) < 9 by decide]

private theorem eliminated (a : A) : part a (0 : Space → ℝ) = 0 := by
  funext y
  simp [part]

private theorem slice_minor (M : Matrix (Fin 10) (Fin 10) ℝ) (f : Fin 8 → Space → ℝ)
    (G : A → A → Space → ℝ) (u₀ : Space → ℝ) (x : Space) (c : ℝ) (hc : c ≠ 0)
    (hs : (sliceMatrix f G x).det ≠ 0)
    (top : ∀ (a : A) (j : Fin 9), M (a.castAdd 7) j.castSucc = part a (positions f u₀ j.castSucc) x)
    (low : ∀ (s : Fin 6) (j : Fin 9), M (Fin.natAdd 4 s) j.castSucc =
      part (slots s).1 (part (slots s).2 (positions f u₀ j.castSucc)) x)
    (upperScalar : ∀ a : A, M (a.castAdd 7) (Fin.last 9) = 0)
    (finalCol : ∀ s : Fin 6, M (Fin.natAdd 4 s) (Fin.last 9) = c * G (slots s).1 (slots s).2 x)
    (pivot : M 3 (Fin.last 8).castSucc ≠ 0) : M.det ≠ 0 := by
  apply FormalCauchy.regular_from_minor M (sliceMatrix f G x) hs c hc
  · intro i k
    induction i using Fin.addCases (m:=3) (n:=6) with
    | left a => simp [keepRow,top,positions,sliceMatrix,a.isLt,k.isLt]
    | right s => simp [keepRow,low,positions,sliceMatrix,k.isLt]
  · intro i
    induction i using Fin.addCases (m:=3) (n:=6) with
    | left a => simp only [keepRow,Fin.addCases_left,top,positions,Fin.lastCases_castSucc,Fin.lastCases_last,eliminated,Pi.zero_apply]
    | right s => simp only [keepRow,Fin.addCases_right,low,positions,Fin.lastCases_castSucc,Fin.lastCases_last,eliminated,Pi.zero_apply]
  · intro i
    induction i using Fin.addCases (m:=3) (n:=6) with
    | left a =>
      simp only [keepRow,Fin.addCases_left,upperScalar]
      simp [sliceMatrix,a.isLt,show ¬ ((8 : Fin 9) : ℕ) < 8 by decide]
    | right s =>
      simp only [keepRow,Fin.addCases_right,finalCol]
      simp [sliceMatrix,show ¬ ((8 : Fin 9) : ℕ) < 8 by decide,mul_comm]
  · exact pivot

private theorem timePivot (g : Metric) (q : Args) :
    rows (jet g q) 3 (Fin.last 8).castSucc = q.2.1.2.2 (Fin.last 8).castSucc := by
  unfold rows
  rw [dif_pos (show (3 : Fin 10).val < 4 by decide),
      dif_pos (show (Fin.last 8).castSucc.val < 9 by decide)]
  change slope q.2.1 (Fin.last 3) (Fin.last 8).castSucc = _
  simp only [slope, Fin.lastCases_last]

/-- The logarithmic first-order formulation is noncharacteristic under the
same slice hypotheses as the positive-factor formulation. -/
theorem initial_regular (g : Metric) (f v : Fin 8 → Space → ℝ) (u₀ r u₁ : Space → ℝ)
    (x : Space) (hs : (sliceMatrix f (tangentialMetric g) x).det ≠ 0) (hr : r x ≠ 0) :
    determinant g (initialPoint (initialState (positions f u₀) (velocities v r u₁)) x) ≠ 0 := by
  let q := initialPoint (initialState (positions f u₀) (velocities v r u₁)) x
  change determinant g q ≠ 0
  unfold determinant
  apply slice_minor (rows (jet g q)) f (tangentialMetric g) u₀ x (Real.exp (2*u₀ x)) (Real.exp_ne_zero _) hs
  · exact upper g q
  · exact lower g q
  · intro a
    have ha : (a.castAdd 7).val < 4 := Nat.lt_trans a.isLt (by decide : 3 < 4)
    unfold rows
    rw [dif_pos ha, dif_neg (show ¬ (Fin.last 9).val < 9 by decide)]
  · intro s
    have logVal : q.2.1.1 9 = u₀ x := by
      change positions f u₀ (9 : Fin 10) x = _
      rw [show (9 : Fin 10) = Fin.last 9 by decide]
      simp only [positions, Fin.lastCases_last]
    rw [scalar, logVal]
    rfl
  · rw [timePivot]
    change velocities v r u₁ (Fin.last 8).castSucc x ≠ 0
    simpa only [velocities, Fin.lastCases_castSucc, Fin.lastCases_last] using hr

/-- Insert the actual slice data into the classical CK application. This is the
analytic evolution step; constructing the slice and proving smooth openness
are separate theorems. -/
theorem local_evolution_from_slice (ck : FirstOrderCK) (g : Metric)
    (f v : Fin 8 → Space → ℝ) (u₀ r u₁ : Space → ℝ) (x : Space)
    (hf : ∀ k, AnalyticAt ℝ (f k) x) (hv : ∀ k, AnalyticAt ℝ (v k) x)
    (hlog : AnalyticAt ℝ u₀ x) (hroot : AnalyticAt ℝ r x) (hlogt : AnalyticAt ℝ u₁ x)
    (hg : ∀ i j, AnalyticAt ℝ (g i j) (x,0))
    (hs : (sliceMatrix f (tangentialMetric g) x).det ≠ 0) (hr : r x ≠ 0) :
    HasLocalEvolution g (positions f u₀) (velocities v r u₁) x := by
  apply local_evolution_of_CK ck g (positions f u₀) (velocities v r u₁) x
  · intro j
    induction j using Fin.lastCases with
    | last => simpa only [positions,Fin.lastCases_last] using hlog
    | cast k =>
      induction k using Fin.lastCases with
      | last => simpa only [positions,Fin.lastCases_castSucc,Fin.lastCases_last] using
          (analyticAt_const : AnalyticAt ℝ (fun _ : Space => (0:ℝ)) x)
      | cast l => simpa only [positions,Fin.lastCases_castSucc] using hf l
  · intro j
    induction j using Fin.lastCases with
    | last => simpa only [velocities,Fin.lastCases_last] using hlogt
    | cast k =>
      induction k using Fin.lastCases with
      | last => simpa only [velocities,Fin.lastCases_castSucc,Fin.lastCases_last] using hroot
      | cast l => simpa only [velocities,Fin.lastCases_castSucc] using hv l
  · exact hg
  · exact initial_regular g f v u₀ r u₁ x hs hr

end
end Conformal49.CKFirstOrder
