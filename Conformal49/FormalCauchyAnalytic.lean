import Conformal49.FactorTimeEquations

/-! Spatial analyticity of every coefficient of the formal time series on one
open slice. The final theorem uses a single analytic space-time input metric. -/
namespace Conformal49.FormalCauchy
noncomputable section
open Schlafli.FourDimAnalyticSlice (part_analytic)
open CKNormalForm (I A Y time spatial)
open Filter
open scoped Topology
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

private def AnalyticData {k : ℕ} (e : Expr k) (x : X) : Prop :=
  match e with
  | .unknown _ => True
  | .given s => ∀ j, AnalyticAt ℝ (s j) x
  | .lift f | .space _ f | .tm f | .scale _ f => AnalyticData f x
  | .plus f g | .minus f g | .times f g => AnalyticData f x ∧ AnalyticData g x
  | .total f => ∀ i, AnalyticData (f i) x

private def AnalyticThrough (U : History) (m : ℕ) (x : X) : Prop :=
  ∀ j ≤ m, ∀ i, AnalyticAt ℝ (U j i) x

private theorem AnalyticThrough.mono {U : History} {m l : ℕ} {x : X}
    (h : AnalyticThrough U m x) (hle : l ≤ m) : AnalyticThrough U l x :=
  fun j hj => h j (hj.trans hle)

private theorem eval_analytic {k : ℕ} (e : Expr k) (n : ℕ) {U : History} {x : X}
    (he : AnalyticData e x) (hu : AnalyticThrough U (n+k) x) :
    AnalyticAt ℝ (eval e U n) x := by
  induction e generalizing n with
  | unknown c => exact hu n (by omega) c
  | given s => exact he n
  | lift f ih => exact ih n he (hu.mono (by omega))
  | space a f ih => exact part_analytic (ih n he hu)
  | tm f ih => exact analyticAt_const.mul (ih (n+1) he (hu.mono (by omega)))
  | plus f g ih jh => exact (ih n he.1 hu).add (jh n he.2 hu)
  | minus f g ih jh => exact (ih n he.1 hu).sub (jh n he.2 hu)
  | scale r f ih => exact analyticAt_const.mul (ih n he hu)
  | total f ih => exact Finset.analyticAt_sum _ (fun i _ => ih i n (he i) hu)
  | times f g ih jh =>
    change AnalyticAt ℝ (fun y => ∑ j : Fin (n+1),
      eval f U j.val y * eval g U (n-j.val) y) x
    apply Finset.analyticAt_sum
    intro j _
    exact (ih j.val he.1 (hu.mono (by have := j.isLt; omega))).mul
      (jh (n-j.val) he.2 (hu.mono (by omega)))

private def MetricAnalytic (g : MetricSeries) (x : X) : Prop :=
  ∀ i j m, AnalyticAt ℝ (g i j m) x

private theorem anyDeriv_data (i : I) (e : Expr 0) {x : X} (h : AnalyticData e x) :
    AnalyticData (anyDeriv i e) x := by
  unfold anyDeriv
  split <;> exact h

private theorem row_data (g : MetricSeries) {x : X} (hg : MetricAnalytic g x)
    (r c : Fin 10) : AnalyticData (rowExpr g r c) x := by
  unfold rowExpr
  split <;> split
  · apply anyDeriv_data
    trivial
  · exact fun _ => analyticAt_const
  · trivial
  · exact hg _ _

private theorem rhs_data (g : MetricSeries) {x : X} (hg : MetricAnalytic g x)
    (r : Fin 10) : AnalyticData (rhsExpr g r) x := by
  have hmetric (i j : I) : AnalyticData (hj g i j) x := ⟨trivial, hg i j⟩
  unfold rhsExpr
  split
  · exact ⟨hmetric _ _, anyDeriv_data _ _ (hmetric _ _)⟩
  · dsimp only
    refine ⟨fun _ => ⟨trivial,trivial⟩, ⟨⟨⟨hmetric _ _, hmetric _ _⟩, ?_⟩, hmetric _ _⟩⟩
    exact ⟨⟨trivial, fun m => analyticAt_const.mul (analyticAt_const.mul (hg _ _ (m+1+1)))⟩,
      ⟨trivial, fun m => analyticAt_const.mul (hg _ _ (m+1))⟩⟩

private theorem mat_entry_analytic (g : MetricSeries) (U : History) (n : ℕ) {x : X}
    (hg : MetricAnalytic g x) (hu : AnalyticThrough U (n+1) x) (r c : Fin 10) :
    AnalyticAt ℝ (fun y => mat g U n y r c) x :=
  eval_analytic (rowExpr g r c) n (row_data g hg r c) hu

private theorem tail_entry_analytic (g : MetricSeries) (U : History) (n : ℕ) {x : X}
    (hg : MetricAnalytic g x) (hu : AnalyticThrough U (n+1) x) (r : Fin 10) :
    AnalyticAt ℝ (fun y => tail g U n y r) x := by
  simp only [tail, Finset.sum_apply, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_sum
  intro j _
  have hj := j.isLt
  apply Finset.analyticAt_sum
  intro i _
  exact (mat_entry_analytic g U (j.val+1) hg (hu.mono (by omega)) r i).mul
    (analyticAt_const.mul (hu (n-1-j.val+2) (by omega) i))

private theorem analytic_scaled_solve {m : ℕ} (M : X → Matrix (Fin m) (Fin m) ℝ)
    (r : X → Fin m → ℝ) (s : ℝ) (i : Fin m) {x : X}
    (hm : ∀ a c, AnalyticAt ℝ (fun y => M y a c) x)
    (hr : ∀ a, AnalyticAt ℝ (fun y => r y a) x) (hd : (M x).det ≠ 0) :
    AnalyticAt ℝ (fun y => s * CKNormalForm.cramerSolve (M y) (r y) i) x := by
  have hh := Schlafli.FourDimAnalyticSlice.solve_analytic M r hm hr hd
  have hi := (analyticAt_pi_iff.mp hh) i
  change AnalyticAt ℝ (fun y => s * Schlafli.FourDimAnalyticSlice.solve M r y i) x
  exact (analyticAt_const (v := s)).mul hi

private theorem advance_analytic (g : MetricSeries) (n : ℕ) (U : History) {x : X}
    (hg : MetricAnalytic g x) (hu : AnalyticThrough U (n+1) x)
    (hd : (mat g U 0 x).det ≠ 0) (i : Fin 10) : AnalyticAt ℝ (advance g n U i) x := by
  exact analytic_scaled_solve (mat g U 0) (fun y => right g U n y - tail g U n y)
    (weight n)⁻¹ i (fun a c => mat_entry_analytic g U 0 hg (hu.mono (by omega)) a c)
    (fun a => (eval_analytic (rhsExpr g a) n (rhs_data g hg a) hu).sub
      (tail_entry_analytic g U n hg hu a)) hd

/-- For analytic metric coefficients and analytic initial position and velocity,
each recursively constructed time coefficient is analytic in the spatial variables
at every noncharacteristic point of the initial slice. -/
theorem coeffs_analytic (g : MetricSeries) (u v : Fields) {x : X}
    (hg : ∀ i j m, AnalyticAt ℝ (g i j m) x)
    (hu : ∀ i, AnalyticAt ℝ (u i) x) (hv : ∀ i, AnalyticAt ℝ (v i) x)
    (hd : (mat g (initial u v) 0 x).det ≠ 0) (n : ℕ) (i : Fin 10) :
    AnalyticAt ℝ (coeffs g u v n i) x := by
  have hn : (mat g (coeffs g u v) 0 x).det ≠ 0 := by
    intro hz
    exact hd ((congrArg Matrix.det (mat_congr g 0 x (same_initial g u v))).symm.trans hz)
  induction n using Nat.strong_induction_on generalizing i with
  | h k ih =>
    match k with
    | 0 => simpa only [coeffs.eq_1] using hu i
    | 1 => simpa only [coeffs.eq_2] using hv i
    | j+2 =>
      rw [coeffs_next]
      exact advance_analytic g j _ hg (fun m hm l => ih m (by omega) l) hn i

def timeDerivative (f : AnalyticTimeStep.World → ℝ) : ℕ → AnalyticTimeStep.World → ℝ
  | 0 => f
  | n+1 => Schlafli.FourDimAnalyticSlice.part time (timeDerivative f n)

def metricTaylor (G : AnalyticTimeStep.Input) : MetricSeries := fun i j n y =>
  (n.factorial : ℝ)⁻¹ * timeDerivative (G i j) n (AnalyticTimeStep.includeSlice y)

theorem timeDerivative_analytic {f : AnalyticTimeStep.World → ℝ} {p : AnalyticTimeStep.World}
    (hf : AnalyticAt ℝ f p) (n : ℕ) : AnalyticAt ℝ (timeDerivative f n) p := by
  induction n with
  | zero => exact hf
  | succ n ih => exact part_analytic ih

theorem metricTaylor_analytic (G : AnalyticTimeStep.Input) (i j : I) (n : ℕ) (x : X)
    (hg : AnalyticAt ℝ (G i j) (AnalyticTimeStep.includeSlice x)) :
    AnalyticAt ℝ (metricTaylor G i j n) x := by
  exact (analyticAt_const (v := (n.factorial : ℝ)⁻¹)).mul
    ((timeDerivative_analytic hg n).comp (AnalyticTimeStep.analytic_slice x))

private theorem det_near {m : ℕ} (M : X → Matrix (Fin m) (Fin m) ℝ) (x : X)
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x) (hd : (M x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 :=
  (Schlafli.FourDimAnalyticSlice.det_analytic M hM).continuousAt.eventually_ne hd

private theorem initial_regular_near (g : MetricSeries) (u v : Fields) (x : X)
    (hg : MetricAnalytic g x) (hu : ∀ i, AnalyticAt ℝ (u i) x)
    (hv : ∀ i, AnalyticAt ℝ (v i) x) (hd : (mat g (initial u v) 0 x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (mat g (initial u v) 0 y).det ≠ 0 := by
  have hin : AnalyticThrough (initial u v) 1 x := by
    intro n hn i
    interval_cases n
    · exact hu i
    · exact hv i
  exact det_near (mat g (initial u v) 0) x (mat_entry_analytic g _ 0 hg hin) hd

private theorem common_of_eventually (g : MetricSeries) (u v : Fields) (x : X)
    (h : ∀ᶠ y in 𝓝 x, MetricAnalytic g y ∧ (∀ i, AnalyticAt ℝ (u i) y) ∧
      (∀ i, AnalyticAt ℝ (v i) y) ∧ (mat g (initial u v) 0 y).det ≠ 0) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (∀ n i, AnalyticOnNhd ℝ (coeffs g u v n i) V) ∧
      ∀ y ∈ V, (mat g (initial u v) 0 y).det ≠ 0 ∧
        ∀ n, convolution g (coeffs g u v) n y = right g (coeffs g u v) n y := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp h
  refine ⟨V, hVo, hx, ?_, ?_⟩
  · intro n i y hy
    obtain ⟨hyg, hyu, hyv, hyd⟩ := hV hy
    exact coeffs_analytic g u v hyg hyu hyv hyd n i
  · intro y hy
    have hyd := (hV hy).2.2.2
    exact ⟨hyd, formal_equations g u v y hyd⟩

/-- A joint analytic metric, analytic initial data, and one invertible matrix at
the center suffice for ALL coefficient functions and equations on ONE open slice.
The positive radius of convergence in the transverse variable is a further assertion. -/
theorem common_spatial_domain (G : AnalyticTimeStep.Input) (u v : Fields) (x : X)
    (hg : ∀ i j, AnalyticAt ℝ (G i j) (AnalyticTimeStep.includeSlice x))
    (hu : ∀ i, AnalyticAt ℝ (u i) x) (hv : ∀ i, AnalyticAt ℝ (v i) x)
    (hd : (mat (metricTaylor G) (initial u v) 0 x).det ≠ 0) :
    let g := metricTaylor G
    let U := coeffs g u v
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (∀ n i, AnalyticOnNhd ℝ (U n i) V) ∧
      ∀ y ∈ V, (mat g (initial u v) 0 y).det ≠ 0 ∧
        ∀ n, convolution g U n y = right g U n y := by
  have huE : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (u i) y :=
    eventually_all.mpr (fun i => (hu i).eventually_analyticAt)
  have hvE : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (v i) y :=
    eventually_all.mpr (fun i => (hv i).eventually_analyticAt)
  have hgE : ∀ᶠ p in 𝓝 (AnalyticTimeStep.includeSlice x), ∀ i j, AnalyticAt ℝ (G i j) p :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hg i j).eventually_analyticAt))
  have hp := (AnalyticTimeStep.analytic_slice x).continuousAt.tendsto.eventually hgE
  have hdE := initial_regular_near (metricTaylor G) u v x
    (fun i j n => metricTaylor_analytic G i j n x (hg i j)) hu hv hd
  apply common_of_eventually (metricTaylor G) u v x
  filter_upwards [huE, hvE, hp, hdE] with y hyu hyv hyg hyd
  exact ⟨fun i j n => metricTaylor_analytic G i j n y (hyg i j), hyu, hyv, hyd⟩

end
end Conformal49.FormalCauchy
