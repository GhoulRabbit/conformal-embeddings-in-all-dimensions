import Schlafli.NashSmoothLimit
import Schlafli.ThreeParameterEmbedding
import Schlafli.Rescaling
import Schlafli.CoordinateTransfer
import Schlafli.FiniteToSmooth

namespace Schlafli.NewtonRealization
open ThreePolynomialSeed ThreeParameterMap ThreeParameterEmbedding NashSmoothLimit Rescaling
open Filter
open scoped Topology NNReal
noncomputable section

abbrev Smooth := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)

def metric (g : Vec → Matrix (Fin 3) (Fin 3) ℝ) (x p q : Vec) : ℝ :=
  ∑ i, ∑ j, g x i j * p i * q j

/-- An actual controlled correction series for the scaled target produces
all witnesses required by the local conformal target at the chart origin.
The positivity and derivative margins are only imposed on the partial sums. -/
theorem realise_at_origin
    (g : Vec → Matrix (Fin 3) (Fin 3) ℝ) (Ω D : Set Vec)
    (hD : IsOpen D) (hconv : Convex ℝ D) (hzero : 0 ∈ D)
    {s r c : ℝ} (hs : 0 < s) (hr : 0 < r) (hc : 0 < c)
    (included : ∀ x ∈ D, r • x ∈ Ω)
    (U₀ : Vec → Vec) (V₀ : Vec → Normal) (w₀ : Vec → ℝ)
    (U : ℕ → Vec → Vec) (V : ℕ → Vec → Normal) (w : ℕ → Vec → ℝ)
    (su : ContDiff ℝ Smooth U₀) (sv : ContDiff ℝ Smooth V₀) (sw : ContDiff ℝ Smooth w₀)
    (bu : Controlled U) (bv : Controlled V) (bw : Controlled w)
    (err : ∀ x ∈ D, ∀ p q, Tendsto (fun n =>
      (metric g (r • x) p q-dot p q)/s -
        reducedMap s (stage U₀ U n) (stage V₀ V n) (stage w₀ w n) x p q) atTop (𝓝 0))
    (margin : ∀ n x, x ∈ D → c ≤ 1+s*stage w₀ w n x)
    {K : ℝ≥0} (hK : K < 1)
    (tangent : ∀ n x, x ∈ D → ‖s • fderiv ℝ (stage U₀ U n) x‖ ≤ (K:ℝ)) :
    CoordinateTransfer.LocalSolutionAt 3 5 Ω 0 g := by
  let u := solution U₀ U
  let v := solution V₀ V
  let w' := solution w₀ w
  obtain ⟨cu,cv,cw,eq⟩ := solve_from_series s D _ U₀ V₀ w₀ U V w su sv sw bu bv bw err
  let F := map5 s u v
  let a := fun x => (1+s*w' x)⁻¹
  have pos (x : Vec) (hx : x ∈ D) : 0 < 1+s*w' x := by
    have hw := (seed_and_series w₀ w sw bw).2 x
    exact hc.trans_le (ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul hw.1))
      (Filter.Eventually.of_forall (fun n => margin n x hx)))
  have du : Differentiable ℝ u := cu.differentiable (by simp [Smooth])
  have dv : Differentiable ℝ v := cv.differentiable (by simp [Smooth])
  have emb : Topology.IsEmbedding (fun x : D => F x.val) := by
    apply map5_isEmbedding_of_derivative hconv hK (fun x _ => (du x).const_smul s) _ cv.continuous.continuousOn
    intro x hx
    have hu := ((seed_and_series U₀ U su bu).2 x).2
    have bound : ‖s • fderiv ℝ u x‖ ≤ (K:ℝ) :=
      le_of_tendsto (tendsto_const_nhds.smul hu).norm (Filter.Eventually.of_forall (fun n => tangent n x hx))
    change ‖fderiv ℝ (fun y => s • u y) x‖ ≤ (K:ℝ)
    rw [((du x).hasFDerivAt.const_smul s).fderiv]
    exact bound
  have smoothF : ContDiff ℝ Smooth F := map5_smooth _ cu cv
  have smootha : ContDiffOn ℝ Smooth a D :=
    (contDiff_const.add (contDiff_const.mul cw)).contDiffOn.inv (fun x hx => (pos x hx).ne')
  refine ⟨dilatedDomain r D,dilatedMap r F,fun y => a (r⁻¹ • y),dilatedDomain_open hD r,
    ?_,?_,contDiffOn_dilatedMap smoothF.contDiffOn r, contDiffOn_factor smootha r,
    (fun y hy => inv_pos.mpr (pos _ hy)), isEmbedding_dilatedMap hr.ne' emb,?_⟩
  · simpa [dilatedDomain] using hzero
  · intro y hy
    simpa [smul_smul,hr.ne'] using included _ hy
  · intro y hy p q
    let x := r⁻¹ • y
    have hx : x ∈ D := hy
    have gm := (conformal_factor hs.le w' (du x) (dv x) (pos x hx)).2 p q
    rw [eq x hx p q] at gm
    have undo : r • x = y := by simp [x,smul_smul,hr.ne']
    rw [undo] at gm
    have diff := fderiv_dilatedMap hr.ne' (smoothF.differentiable (by simp [Smooth]) x)
    change (∑ i : Fin 5, fderiv ℝ (dilatedMap r F) y p i * fderiv ℝ (dilatedMap r F) y q i) = _
    rw [diff]
    change inducedGram F x p q = _
    convert gm using 1
    change (1+s*w' x)⁻¹*metric g y p q = _
    congr 1
    field_simp

#print axioms realise_at_origin

/-- Data to be furnished by the fixed-ball PDE and the smoothing bounds.
Each inequality tests finite partial sums only. There is no hypothesis
asserting convergence, existence of a limiting map, or an exact metric. -/
structure FiniteConstruction (Ω : Set Vec) (g : Vec → Matrix (Fin 3) (Fin 3) ℝ) where
  domain : Set Vec
  isOpen : IsOpen domain
  convex : Convex ℝ domain
  origin : 0 ∈ domain
  s : ℝ
  r : ℝ
  c : ℝ
  pos_s : 0 < s
  pos_r : 0 < r
  pos_c : 0 < c
  included : ∀ x ∈ domain, r • x ∈ Ω
  θ : ℕ → ℝ
  e : ℕ → ℝ
  estimates : FiniteToSmooth.FiniteEstimates θ e
  U₀ : Vec → Vec
  V₀ : Vec → Normal
  w₀ : Vec → ℝ
  Us : ℕ → Vec → Vec
  Vs : ℕ → Vec → Normal
  ws : ℕ → Vec → ℝ
  su : ContDiff ℝ Smooth U₀
  sv : ContDiff ℝ Smooth V₀
  sw : ContDiff ℝ Smooth w₀
  bu : FiniteToSmooth.IncrementBounds estimates Us
  bv : FiniteToSmooth.IncrementBounds estimates Vs
  bw : FiniteToSmooth.IncrementBounds estimates ws
  error : ∀ x ∈ domain, ∀ p q, ∃ M : ℝ, ∀ n, estimates.guard n < estimates.ρ →
    |(metric g (r • x) p q-dot p q)/s -
        reducedMap s (stage U₀ Us n) (stage V₀ Vs n) (stage w₀ ws n) x p q| ≤ M*e n
  margin : ∀ n x, x ∈ domain → c ≤ 1+s*stage w₀ ws n x
  K : ℝ≥0
  small : K < 1
  tangent : ∀ n x, x ∈ domain → ‖s • fderiv ℝ (stage U₀ Us n) x‖ ≤ (K:ℝ)

theorem solution_of_finite_construction {Ω : Set Vec} {g : Vec → Matrix (Fin 3) (Fin 3) ℝ}
    (b : FiniteConstruction Ω g) : CoordinateTransfer.LocalSolutionAt 3 5 Ω 0 g := by
  apply realise_at_origin g Ω b.domain b.isOpen b.convex b.origin b.pos_s b.pos_r b.pos_c
    b.included b.U₀ b.V₀ b.w₀ b.Us b.Vs b.ws b.su b.sv b.sw
    (FiniteToSmooth.increments_controlled b.estimates b.bu) (FiniteToSmooth.increments_controlled b.estimates b.bv)
    (FiniteToSmooth.increments_controlled b.estimates b.bw) _ b.margin b.small b.tangent
  obtain ⟨guard,_,lim⟩ := FiniteToSmooth.guard_and_decay b.estimates
  intro x hx p q
  obtain ⟨M,bound⟩ := b.error x hx p q
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => bound n (guard n))
  simpa using (tendsto_const_nhds (x:=M) (f:=atTop)).mul lim

/-- Conditional reduction of the project's original, fully quantified goal. -/
theorem finite_constructions_suffice
    (produce : ∀ (Ω : Set Vec) (g : Vec → Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen Ω → 0 ∈ Ω → (∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω) →
      (∀ x ∈ Ω, (g x).PosDef) → g 0=1 → Nonempty (FiniteConstruction Ω g)) :
    Schlafli.LocalConformal35 := by
  apply CoordinateTransfer.normalized_implies_conformal35
  intro Ω g ho hz sm pd at0
  obtain ⟨data⟩ := produce Ω g ho hz sm pd at0
  exact solution_of_finite_construction data

#print axioms finite_constructions_suffice
end
end Schlafli.NewtonRealization
