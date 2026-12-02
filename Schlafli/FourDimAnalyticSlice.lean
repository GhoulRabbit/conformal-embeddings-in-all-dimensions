import Schlafli.FourDimSeed
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Analytic initial data on the three-dimensional Cauchy slice of section 5.
Coordinates 0..7 parametrize the target hyperplane; coordinate 8 is the scalar. -/
namespace Schlafli.FourDimAnalyticSlice
open scoped Topology
open Filter FourDimSeed
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Nine := Fin (8+1) → ℝ
abbrev Square := Matrix (Fin (8+1)) (Fin (8+1)) ℝ

/-- Coordinate derivative of a scalar function on the slice. -/
def part {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem part_analytic {n : ℕ} {i : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (part i f) x := by
  exact ((h.fderiv.contDiffAt).clm_apply contDiffAt_const).analyticAt

theorem det_analytic {n : ℕ} (A : Space → Matrix (Fin n) (Fin n) ℝ) {x : Space}
    (h : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) :
    AnalyticAt ℝ (fun y => (A y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro s _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_prod _ (fun i _ => h (s i) i)

/-- Cramer's rule, with the formula totalized away from the working neighborhood. -/
def solve {n : ℕ} (A : Space → Matrix (Fin n) (Fin n) ℝ) (b : Space → Fin n → ℝ) (y : Space) : Fin n → ℝ :=
  ((A y).det)⁻¹ • Matrix.cramer (A y) (b y)

theorem solve_analytic {n : ℕ} (A : Space → Matrix (Fin n) (Fin n) ℝ) (b : Space → Fin n → ℝ) {x : Space}
    (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hb : ∀ i, AnalyticAt ℝ (fun y => b y i) x) (hd : (A x).det ≠ 0) :
    AnalyticAt ℝ (solve A b) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℝ (fun y => ((A y).det)⁻¹ * Matrix.cramer (A y) (b y) i) x
  simp_rw [Matrix.cramer_apply]
  apply ((det_analytic A hA).fun_inv hd).mul
  apply det_analytic
  intro r c
  by_cases he : c = i
  · simpa [Matrix.updateCol_apply, he] using hb r
  · simpa [Matrix.updateCol_apply, he] using hA r c

theorem solve_eq {n : ℕ} (A : Space → Matrix (Fin n) (Fin n) ℝ) (b : Space → Fin n → ℝ) (y : Space)
    (hd : (A y).det ≠ 0) : (A y).mulVec (solve A b y) = b y := by
  rw [solve, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- f is the analytic slice isometry into the eight-dimensional hyperplane.
g is the induced slice part of the prescribed metric. -/
def sliceMatrix (f : Fin 8 → Space → ℝ) (g : Fin 3 → Fin 3 → Space → ℝ)
    (x : Space) : Square := fun r c =>
  if hr : r.val < 3 then
    if hc : c.val < 8 then part ⟨r.val,hr⟩ (f ⟨c.val,hc⟩) x else 0
  else
    let ij := slots ⟨r.val-3, by omega⟩
    if hc : c.val < 8 then part ij.1 (part ij.2 (f ⟨c.val,hc⟩)) x else g ij.1 ij.2 x

/-- The upper rows prescribe g_ta; the lower rows prescribe Γ_ab,t(g). -/
def sliceRhs (mixed : Fin 3 → Space → ℝ) (gamma : Fin 3 → Fin 3 → Space → ℝ)
    (x : Space) : Nine := fun r =>
  if hr : r.val < 3 then mixed ⟨r.val,hr⟩ x
  else
    let ij := slots ⟨r.val-3, by omega⟩
    gamma ij.1 ij.2 x

def radicand {m : ℕ} (tt : Space → ℝ) (v : Space → Fin (m+1) → ℝ) (x : Space) : ℝ :=
  tt x - ∑ i : Fin m, (v x i.castSucc)^2

private theorem local_data {m : ℕ}
    (A : Space → Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (b : Space → Fin (m+1) → ℝ)
    (tt : Space → ℝ) (x : Space)
    (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hrhs : ∀ i, AnalyticAt ℝ (fun y => b y i) x)
    (ht : AnalyticAt ℝ tt x) (hd : (A x).det ≠ 0) (hb : b x = 0) (hpos : 0 < tt x) :
    ∃ (U : Set Space) (v : Space → Fin (m+1) → ℝ) (r : Space → ℝ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℝ v U ∧ AnalyticOnNhd ℝ r U ∧
      v x = 0 ∧ ∀ y ∈ U, (A y).det ≠ 0 ∧
        (A y).mulVec (v y) = b y ∧
        0 < r y ∧ (∑ i : Fin m, (v y i.castSucc)^2) + (r y)^2 = tt y := by
  let v := solve A b
  have hv : AnalyticAt ℝ v x := by
    dsimp only [v]
    exact solve_analytic A b (x := x) hA hrhs hd
  have hz : v x = 0 := by simp [v, solve, hb]
  have hr : AnalyticAt ℝ (radicand tt v) x :=
    ht.sub (Finset.analyticAt_sum _ (fun i _ => ((analyticAt_pi_iff.mp hv) i.castSucc).pow 2))
  have hp : 0 < radicand tt v x := by simpa [radicand, hz] using hpos
  have hs : AnalyticAt ℝ (fun y => Real.sqrt (radicand tt v y)) x :=
    ((Real.contDiffAt_sqrt hp.ne').analyticAt).comp hr
  have hall : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ v y ∧
      AnalyticAt ℝ (fun q => Real.sqrt (radicand tt v q)) y ∧
      (A y).det ≠ 0 ∧ 0 < radicand tt v y := by
    filter_upwards [hv.eventually_analyticAt, hs.eventually_analyticAt,
      (det_analytic A hA).continuousAt.eventually_ne hd,
      hr.continuousAt.eventually (lt_mem_nhds hp)] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨U,hU,hop,hx⟩ := mem_nhds_iff.mp hall
  refine ⟨U,v,(fun q => Real.sqrt (radicand tt v q)),hop,hx,fun y hy => (hU hy).1,fun y hy => (hU hy).2.1,hz,?_⟩
  intro y hy
  obtain ⟨_,_,hdy,hpy⟩ := hU hy
  have eqn := solve_eq A b y hdy
  change (A y).mulVec (v y) = b y at eqn
  refine ⟨hdy, eqn, Real.sqrt_pos.mpr hpy, ?_⟩
  rw [Real.sq_sqrt hpy.le]
  unfold radicand
  ring

/-- All fields, both strict inequalities and all Cauchy equations hold on a
single open neighborhood. The final coordinate of v stores w=u_t, so the
squared-length constraint uses only its first eight entries. -/
theorem cauchy_data (f : Fin 8 → Space → ℝ) (g : Fin 3 → Fin 3 → Space → ℝ)
    (mixed : Fin 3 → Space → ℝ) (gamma : Fin 3 → Fin 3 → Space → ℝ)
    (tt : Space → ℝ) (x : Space)
    (hf : ∀ i, AnalyticAt ℝ (f i) x) (hg : ∀ i j, AnalyticAt ℝ (g i j) x)
    (hm : ∀ i, AnalyticAt ℝ (mixed i) x) (hG : ∀ i j, AnalyticAt ℝ (gamma i j) x)
    (ht : AnalyticAt ℝ tt x) (hd : (sliceMatrix f g x).det ≠ 0)
    (hb : sliceRhs mixed gamma x = 0) (hpos : 0 < tt x) :
    ∃ (U : Set Space) (v : Space → Nine) (r : Space → ℝ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℝ v U ∧ AnalyticOnNhd ℝ r U ∧
      v x = 0 ∧ ∀ y ∈ U, (sliceMatrix f g y).det ≠ 0 ∧
        (sliceMatrix f g y).mulVec (v y) = sliceRhs mixed gamma y ∧
        0 < r y ∧ (∑ i : Fin 8, (v y i.castSucc)^2) + (r y)^2 = tt y := by
  have hA (i j : Fin (8+1)) : AnalyticAt ℝ (fun y => sliceMatrix f g y i j) x := by
    unfold sliceMatrix
    split <;> split
    · exact part_analytic (hf _)
    · exact analyticAt_const
    · exact part_analytic (part_analytic (hf _))
    · exact hg _ _
  have hrhs (i : Fin (8+1)) : AnalyticAt ℝ (fun y => sliceRhs mixed gamma y i) x := by
    unfold sliceRhs
    split
    · exact hm _
    · exact hG _ _
  exact local_data (m := 8) (sliceMatrix f g) (sliceRhs mixed gamma) tt x hA hrhs ht hd hb hpos


abbrev Four := Fin 4 → ℝ
abbrev MetricField := Fin 4 → Fin 4 → Four → ℝ

def slicePoint (y : Space) : Four := Fin.lastCases 0 y

private theorem slicePoint_analytic (y : Space) : AnalyticAt ℝ slicePoint y := by
  apply analyticAt_pi_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [slicePoint, Fin.lastCases_last] using (analyticAt_const : AnalyticAt ℝ (fun _ : Space => (0 : ℝ)) y)
  | cast i => simpa [slicePoint] using (analyticAt_pi_iff.mp (analyticAt_id : AnalyticAt ℝ id y) i)

def metricSlice (G : MetricField) (i j : Fin 3) (y : Space) : ℝ :=
  G i.castSucc j.castSucc (slicePoint y)

def metricMixed (G : MetricField) (i : Fin 3) (y : Space) : ℝ :=
  G (Fin.last 3) i.castSucc (slicePoint y)

def metricTT (G : MetricField) (y : Space) : ℝ :=
  G (Fin.last 3) (Fin.last 3) (slicePoint y)

/-- The first-kind Christoffel rows Γ_ab,t are computed from the full
four-dimensional metric before restriction to the slice. -/
def metricGamma (G : MetricField) (a b : Fin 3) (y : Space) : ℝ :=
  let t := Fin.last 3
  let p := slicePoint y
  (part a.castSucc (G b.castSucc t) p + part b.castSucc (G a.castSucc t) p -
    part t (G a.castSucc b.castSucc) p) / 2

/-- A slice immersion and a full four-dimensional analytic metric in
normal coordinates give the prescribed analytic Cauchy data as soon as
the geometric center minor is nonzero. -/
theorem metric_cauchy_data (f : Fin 8 → Space → ℝ) (G : MetricField) (x : Space)
    (hf : ∀ i, AnalyticAt ℝ (f i) x)
    (hg : ∀ i j, AnalyticAt ℝ (G i j) (slicePoint x))
    (hval : ∀ i j, G i j (slicePoint x) = if i = j then 1 else 0)
    (hder : ∀ i j, fderiv ℝ (G i j) (slicePoint x) = 0)
    (hd : (sliceMatrix f (metricSlice G) x).det ≠ 0) :
    ∃ (U : Set Space) (v : Space → Nine) (r : Space → ℝ),
      IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℝ v U ∧ AnalyticOnNhd ℝ r U ∧
      v x = 0 ∧ ∀ y ∈ U, (sliceMatrix f (metricSlice G) y).det ≠ 0 ∧
        (sliceMatrix f (metricSlice G) y).mulVec (v y) =
          sliceRhs (metricMixed G) (metricGamma G) y ∧
        0 < r y ∧ (∑ i : Fin 8, (v y i.castSucc)^2) + (r y)^2 = metricTT G y := by
  apply cauchy_data f (metricSlice G) (metricMixed G) (metricGamma G) (metricTT G) x hf
  · exact fun _ _ => (hg _ _).comp (slicePoint_analytic x)
  · exact fun _ => (hg _ _).comp (slicePoint_analytic x)
  · intro a b
    unfold metricGamma
    exact (((((part_analytic (hg _ _)).add (part_analytic (hg _ _))).sub
      (part_analytic (hg _ _))).div analyticAt_const (by norm_num)).comp (slicePoint_analytic x))
  · exact (hg _ _).comp (slicePoint_analytic x)
  · exact hd
  · funext r
    unfold sliceRhs
    split
    · simp only [metricMixed, hval, Pi.zero_apply]
      exact if_neg (Ne.symm (Fin.castSucc_ne_last _))
    · simp [metricGamma, part, hder]
  · simp [metricTT, hval]


/-- The actual nine-row slice matrix has nonzero determinant when the
tangent jets are the three coordinate rows and the six normal/scalar
rows separate coefficients. Tangential parts of second jets are arbitrary. -/
theorem center_minor (f : Fin 8 → Space → ℝ) (g : Fin 3 → Fin 3 → Space → ℝ) (x : Space)
    (ht : ∀ a k : Fin 3, part a (f (k.castAdd 5)) x = if k = a then 1 else 0)
    (hn : ∀ (a : Fin 3) (k : Fin 5), part a (f (Fin.natAdd 3 k)) x = 0)
    (hflag : ∀ (z : Normal) (w : ℝ),
      (∀ s : Fin 6, (∑ k : Fin 5,
        part (slots s).1 (part (slots s).2 (f (Fin.natAdd 3 k))) x * z k) +
        g (slots s).1 (slots s).2 x * w = 0) → z = 0 ∧ w = 0) :
    (sliceMatrix f g x).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have topRow (a : Fin 3) (k : Fin 8) :
      sliceMatrix f g x (a.castAdd 6) k.castSucc = part a (f k) x := by
    simp [sliceMatrix, a.isLt, k.isLt]
  have topLast (a : Fin 3) : sliceMatrix f g x (a.castAdd 6) (Fin.last 8) = 0 := by
    have h1 : (a.castAdd 6).val < 3 := a.isLt
    have h2 : ¬ (Fin.last 8).val < 8 := by decide
    simp only [sliceMatrix, dif_pos h1, dif_neg h2]
  have lowRow (s : Fin 6) (k : Fin 8) :
      sliceMatrix f g x (Fin.natAdd 3 s) k.castSucc = part (slots s).1 (part (slots s).2 (f k)) x := by
    simp [sliceMatrix, k.isLt]
  have lowLast (s : Fin 6) :
      sliceMatrix f g x (Fin.natAdd 3 s) (Fin.last 8) = g (slots s).1 (slots s).2 x := by
    have hn8 : ¬ (Fin.last 8).val < 8 := by decide
    simp only [sliceMatrix, dif_neg hn8]
    simp
  have tz (a : Fin 3) : u (a.castAdd 5).castSucc = 0 := by
    have e := congrFun he (a.castAdd 6)
    change (∑ k, sliceMatrix f g x (a.castAdd 6) k * u k) = 0 at e
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add (a := 3) (b := 5)] at e
    rw [topLast] at e
    simpa [topRow, ht, hn] using e
  have rows (s : Fin 6) : (∑ k : Fin 5,
      part (slots s).1 (part (slots s).2 (f (Fin.natAdd 3 k))) x *
      u (Fin.natAdd 3 k).castSucc) + g (slots s).1 (slots s).2 x * u (Fin.last 8) = 0 := by
    have e := congrFun he (Fin.natAdd 3 s)
    change (∑ k, sliceMatrix f g x (Fin.natAdd 3 s) k * u k) = 0 at e
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add (a := 3) (b := 5)] at e
    simpa only [lowRow, lowLast, tz, mul_zero, Finset.sum_const_zero, zero_add] using e
  obtain ⟨nz,wz⟩ := hflag (fun k => u (Fin.natAdd 3 k).castSucc) (u (Fin.last 8)) rows
  apply hu
  funext k
  induction k using Fin.lastCases with
  | last => exact wz
  | cast j =>
    induction j using Fin.addCases (m := 3) (n := 5) with
    | left a => exact tz a
    | right b => exact congrFun nz b


/-- Differentiate the solved Cauchy equations in any tangential direction.
Since v(x)=0 the derivatives of the coefficients cancel. Any proposed
mixed jet matching the derivative of the right hand side is the actual jet. -/
theorem solution_derivative {n : ℕ} (A : Space → Matrix (Fin n) (Fin n) ℝ)
    (b v : Space → Fin n → ℝ) (x h : Space) (z : Fin n → ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hv : ∀ j, DifferentiableAt ℝ (fun y => v y j) x)
    (hd : (A x).det ≠ 0) (hz : v x = 0)
    (he : ∀ᶠ y in 𝓝 x, (A y).mulVec (v y) = b y)
    (hb : ∀ i, fderiv ℝ (fun y => b y i) x h = (A x).mulVec z i) :
    (fun j => fderiv ℝ (fun y => v y j) x h) = z := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  funext i
  have row : (fun y => ∑ j, A y i j * v y j) =ᶠ[𝓝 x] (fun y => b y i) :=
    he.mono (fun y hy => congrFun hy i)
  have diff := congrArg (fun L : Space →L[ℝ] ℝ => L h) (row.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_sum (fun j _ => (hA i j).mul (hv j))] at diff
  simp only [ContinuousLinearMap.sum_apply, fderiv_mul (hA i _) (hv _), hz,
    Pi.zero_apply, zero_smul, add_zero, ContinuousLinearMap.smul_apply, smul_eq_mul] at diff
  exact diff.trans (hb i)

/-- The added target coordinate has zero tangential derivative at the
center when dg_tt=0, v=0 and r>0. This uses the actual norm constraint
in a neighborhood, rather than an independently assigned root jet. -/
theorem root_derivative {m : ℕ} (v : Space → Fin m → ℝ) (r tt : Space → ℝ) (x : Space)
    (hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x)
    (hr : DifferentiableAt ℝ r x) (hz : v x = 0) (hp : 0 < r x)
    (ht : fderiv ℝ tt x = 0)
    (he : ∀ᶠ y in 𝓝 x, (∑ i, (v y i)^2) + (r y)^2 = tt y) :
    fderiv ℝ r x = 0 := by
  have same : (fun y => (∑ i, v y i * v y i) + r y * r y) =ᶠ[𝓝 x] tt := by
    simpa only [pow_two] using he
  have hs : DifferentiableAt ℝ (fun y => ∑ i, v y i * v y i) x :=
    DifferentiableAt.sum (fun i _ => (hv i).mul (hv i))
  have d := same.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_add hs (hr.mul hr), fderiv_sum (fun i _ => (hv i).mul (hv i)),
    fderiv_mul hr hr, ht] at d
  simp only [fderiv_mul (hv _) (hv _), hz, Pi.zero_apply, zero_smul, add_zero,
    Finset.sum_const_zero, zero_add] at d
  ext h
  have ev := congrArg (fun L : Space →L[ℝ] ℝ => L h) d
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.zero_apply] at ev ⊢
  exact (mul_eq_zero.mp (show r x * fderiv ℝ r x h = 0 by linarith only [ev])).resolve_left hp.ne'

#print axioms solution_derivative
#print axioms root_derivative

#print axioms center_minor

#print axioms metric_cauchy_data

#print axioms cauchy_data
end
end Schlafli.FourDimAnalyticSlice

