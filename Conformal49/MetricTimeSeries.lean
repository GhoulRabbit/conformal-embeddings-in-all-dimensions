import Conformal49.FormalCauchyAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The coefficients of the prescribed metric used in the Cauchy recurrence are
its convergent Taylor series along the transverse coordinate line. -/
namespace Conformal49.FormalCauchy
noncomputable section
open CKNormalForm (I time)
open Filter
open scoped Topology

def timeAxis : AnalyticTimeStep.World := Pi.single time 1

def timeLine (p : AnalyticTimeStep.World) (t : ℝ) := p + t • timeAxis

private theorem line_derivative (p : AnalyticTimeStep.World) (t : ℝ) :
    HasDerivAt (timeLine p) timeAxis t := by
  have hs : HasDerivAt (fun s : ℝ => s • timeAxis) timeAxis t := by
    simpa using (hasDerivAt_id t).smul_const timeAxis
  change HasDerivAt (fun s : ℝ => p + s • timeAxis) timeAxis t
  exact hs.const_add p

private theorem line_analytic (p : AnalyticTimeStep.World) (t : ℝ) :
    AnalyticAt ℝ (timeLine p) t :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private theorem restrict_derivative (f : AnalyticTimeStep.World → ℝ) (p : AnalyticTimeStep.World)
    (t : ℝ) (hf : AnalyticAt ℝ f (timeLine p t)) (n : ℕ) :
    iteratedDeriv n (fun s => f (timeLine p s)) t = timeDerivative f n (timeLine p t) := by
  induction n generalizing t with
  | zero => simp [timeDerivative]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have eqn : (iteratedDeriv n (fun s => f (timeLine p s))) =ᶠ[𝓝 t]
        (fun s => timeDerivative f n (timeLine p s)) := by
      filter_upwards [(line_derivative p t).continuousAt.tendsto.eventually hf.eventually_analyticAt]
        with s hs
      exact ih s hs
    rw [eqn.deriv_eq]
    exact ((timeDerivative_analytic hf n).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (line_derivative p t)).deriv

/-- At each base point the transverse series fed into the ten equations has
positive radius and sums to the actual input metric on that line. -/
theorem metric_input_has_time_series (G : AnalyticTimeStep.Input) (i j : I) (x : X)
    (hg : AnalyticAt ℝ (G i j) (AnalyticTimeStep.includeSlice x)) :
    HasFPowerSeriesAt (fun t => G i j (timeLine (AnalyticTimeStep.includeSlice x) t))
      (FormalMultilinearSeries.ofScalars ℝ (fun n => metricTaylor G i j n x)) 0 := by
  let p := AnalyticTimeStep.includeSlice x
  have hp : AnalyticAt ℝ (G i j) (timeLine p 0) := by simpa [timeLine, p] using hg
  have ha := hp.comp (line_analytic p 0)
  have e : (fun n => metricTaylor G i j n x) =
      (fun n => iteratedDeriv n (fun t => G i j (timeLine p t)) 0 / n.factorial) := by
    funext n
    rw [restrict_derivative (G i j) p 0 hp n]
    simp only [timeLine, zero_smul, add_zero, metricTaylor, p]
    ring
  rw [e]
  exact ha.hasFPowerSeriesAt

end
end Conformal49.FormalCauchy
