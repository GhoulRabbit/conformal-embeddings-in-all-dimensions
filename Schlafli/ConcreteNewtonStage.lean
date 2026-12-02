import Schlafli.NewtonRealization
import Schlafli.NewtonPhysicalBounds
import Schlafli.NewtonPointwise
import Schlafli.MovingMetricPair
import Schlafli.NewtonGuard


namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonRealization NashSmoothLimit
open NewtonTorusSmoothing NewtonFourierTail NewtonPhysicalBounds MovingMetricPair
open scoped BigOperators
noncomputable section

abbrev State := (Vec → Vec) × (Vec → Normal) × (Vec → ℝ)
abbrev Raw := (Fin 3 → Field) × (Fin 2 → Field) × Field
abbrev Data := Fin 3 → Fin 3 → Vec → ℝ
abbrev Metric := Vec → Matrix (Fin 3) (Fin 3) ℝ

/-- These are precisely the tangent, normal and scalar components added to
the geometric map, evaluated at the Fourier cutoff on the unit torus. -/
def update (t : ℝ) (v : Raw) : State :=
  ⟨fun x i => realLift t (v.1 i) x, fun x i => realLift t (v.2.1 i) x, realLift t v.2.2⟩

def reducedForm (s : ℝ) (z : State) (x : Vec) : Form :=
  let I₀ := LinearMap.id (R:=ℝ) (M:=Vec)
  let U := (fderiv ℝ z.1 x).toLinearMap
  let V := (fderiv ℝ z.2.1 x).toLinearMap
  let w := z.2.2 x
  w • pairLin I₀ I₀ + (1+s*w) •
    (pairLin U I₀ + pairLin I₀ U + pairLin V V + s • pairLin U U)

theorem reducedForm_apply (s : ℝ) (z : State) (x p q : Vec) :
    reducedForm s z x p q = reducedMap s z.1 z.2.1 z.2.2 x p q := by
  change z.2.2 x*ParameterVariation.dot p q + (1+s*z.2.2 x)*
    (ParameterVariation.dot (fderiv ℝ z.1 x p) q +
     ParameterVariation.dot p (fderiv ℝ z.1 x q) +
     ParameterVariation.dot (fderiv ℝ z.2.1 x p) (fderiv ℝ z.2.1 x q) +
     s*ParameterVariation.dot (fderiv ℝ z.1 x p) (fderiv ℝ z.1 x q)) = _
  simp only [ParameterVariation.dot,Fin.sum_univ_three,Fin.sum_univ_two,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero, reducedMap,ParameterBlowup.reduced,ThreePolynomialSeed.dot]
  ring

def metricForm (G : Matrix (Fin 3) (Fin 3) ℝ) : Form :=
  LinearMap.mk₂ ℝ (fun p q => ∑ i, ∑ j, G i j * p i * q j)
    (by intro p q v; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intro c p q; simp [Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc])
    (by intro p v w; simp [mul_add,Finset.sum_add_distrib])
    (by intro c p q; simp [Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc])

def defect (g : Metric) (r s : ℝ) (z : State) (x : Vec) : Form :=
  s⁻¹ • (metricForm (g (r • x)) - eucl 3) - reducedForm s z x

def entries (g : Metric) (r s : ℝ) (z : State) : Data :=
  fun i j x => defect g r s z x (MovingMetricIdentity.basis i) (MovingMetricIdentity.basis j)

theorem defect_apply (g : Metric) (r s : ℝ) (z : State) (x p q : Vec) :
    defect g r s z x p q =
      (metric g (r • x) p q - ThreePolynomialSeed.dot p q)/s -
        reducedMap s z.1 z.2.1 z.2.2 x p q := by
  change s⁻¹*(metric g (r • x) p q - ParameterVariation.dot p q) - reducedForm s z x p q = _
  rw [reducedForm_apply]
  have ed : ParameterVariation.dot p q = ThreePolynomialSeed.dot p q := by
    simp only [ParameterVariation.dot,ThreePolynomialSeed.dot,Fin.sum_univ_three,Fin.sum_univ_two,
      Finset.univ_eq_empty, Finset.sum_empty,add_zero]
  rw [ed,div_eq_mul_inv,mul_comm s⁻¹]

/-- At every step call the proposed extended linear solver at the current
geometric background, with the actual metric residual as forcing. -/
def orbit (g : Metric) (r s : ℝ) (θ : ℕ → ℝ) (solve : State → Data → Raw)
    (seed : State) : ℕ → State
  | 0 => seed
  | n+1 =>
    let z := orbit g r s θ solve seed n
    z + update (θ n) (solve z (entries g r s z))

def rawStep (g : Metric) (r s : ℝ) (θ : ℕ → ℝ) (solve : State → Data → Raw)
    (seed : State) (n : ℕ) : Raw :=
  let z := orbit g r s θ solve seed n
  solve z (entries g r s z)

private theorem stage_succ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Vec → Y) (u : ℕ → Vec → Y) (n : ℕ) :
    stage f u (n+1) = stage f u n + u n := by
  funext x; simp [stage,Finset.sum_range_succ,add_assoc]

private theorem stage_zero {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Vec → Y) (u : ℕ → Vec → Y) : stage f u 0 = f := by
  funext x; simp [stage]

theorem stage_orbit (g : Metric) (r s : ℝ) (θ : ℕ → ℝ) (solve : State → Data → Raw)
    (seed : State) (n : ℕ) :
    let z := orbit g r s θ solve seed
    let d := fun k => update (θ k) (rawStep g r s θ solve seed k)
    (stage seed.1 (fun k => (d k).1) n,
     stage seed.2.1 (fun k => (d k).2.1) n,
     stage seed.2.2 (fun k => (d k).2.2) n) = z n := by
  dsimp only
  induction n with
  | zero => simp only [stage_zero,orbit]
  | succ n ih =>
    simp only [stage_succ]
    have eq := congrArg (fun y : State =>
      y + update (θ n) (rawStep g r s θ solve seed n)) ih
    exact eq

/-- A bounded extension need only agree on coordinate entries over the ball.
The resulting estimate applies to all real tangent directions. -/
theorem physical_residual (g : Metric) (r s : ℝ) (z : State) (x p q : Vec)
    {j : ℕ} (hj : 3 ≤ j) (F : Fin 3 → Fin 3 → Field) {ε : ℝ}
    (agree : ∀ i k, (F i k (descend x)).re = entries g r s z i k x)
    (energy : ∀ i k, Summable (mass j (coeff (F i k))))
    (small : ∀ i k, normAt j (F i k) ≤ ε) :
    |(metric g (r • x) p q - ThreePolynomialSeed.dot p q)/s -
        reducedMap s z.1 z.2.1 z.2.2 x p q| ≤
      (NewtonPointwise.embeddingConstant * ((∑ i, |p i|) * (∑ k, |q k|))) * ε := by
  rw [← defect_apply, reconstruct]
  unfold entries at agree
  simp_rw [← agree]
  exact NewtonPointwise.metric_residual hj F energy small _ p q

#print axioms stage_orbit
#print axioms physical_residual
end
end Schlafli.ConcreteNewtonStage



