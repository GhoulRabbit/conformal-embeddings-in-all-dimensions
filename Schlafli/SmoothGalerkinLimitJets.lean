import Schlafli.SmoothGalerkinLimitSolution
import Schlafli.SmoothGalerkinLimitRegularity

namespace Schlafli.SmoothGalerkinLimitJets
open Set Filter UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitTrials
open SmoothGalerkinLimitPhysical
open scoped Topology
noncomputable section

def symbol : List (Fin 2) → Mode → ℂ
  | [], _ => 1
  | d::s,k => mult k d*symbol s k

def jets {a b : ℝ} (z : Mode → Trace a b) (s : List (Fin 2)) := field z (symbol s)

theorem growth_symbol (s : List (Fin 2)) (k : Mode) :
    ‖symbol s k‖ ≤ (2*Real.pi)^s.length * growth k^s.length := by
  induction s with
  | nil => simp [symbol]
  | cons d s ih =>
    rw [symbol,norm_mul,List.length_cons,pow_succ,pow_succ]
    refine (mul_le_mul (multi_bound k d) ih (norm_nonneg _) (mul_nonneg (by positivity) (growth_pos _).le)).trans_eq ?_
    ring

private theorem eval_wave (n : Mode) (x y : ℝ) :
    mFourier n (point x y) = fourier (n 0) (x:UnitAddCircle)*fourier (n 1) (y:UnitAddCircle) := by
  simp [mFourier,point,Fin.prod_univ_two]

theorem coord_x (n : Mode) (x y : ℝ) : HasDerivAt (fun r => mFourier n (point r y))
    (mult n 0*mFourier n (point x y)) x := by
  simp only [eval_wave]
  simpa only [mult,div_one,Complex.ofReal_one,mul_assoc] using
    (hasDerivAt_fourier 1 (n 0) x).mul_const (fourier (n 1) (y:UnitAddCircle))

theorem coord_y (n : Mode) (x y : ℝ) : HasDerivAt (fun r => mFourier n (point x r))
    (mult n 1*mFourier n (point x y)) y := by
  simp only [eval_wave]
  convert (hasDerivAt_fourier 1 (n 1) y).const_mul (fourier (n 0) (x:UnitAddCircle)) using 1
  simp [mult]; ring

private theorem poly_deriv {a b : ℝ} {W : Finset Mode} (u : ℝ → State W) (c : ContinuousOn u (Icc a b))
    (i : Comps) (s : List (Fin 2)) (t : Time a b) (x y : ℝ) :
    HasDerivAt (fun r => polynomial u c i (fun _ => 1) (symbol s) (t,point r y))
      (polynomial u c i (fun _ => 1) (symbol (0::s)) (t,point x y)) x ∧
    HasDerivAt (fun r => polynomial u c i (fun _ => 1) (symbol s) (t,point x r))
      (polynomial u c i (fun _ => 1) (symbol (1::s)) (t,point x y)) y := by
  simp only [polynomial_eval,mul_one,symbol]
  constructor
  · convert HasDerivAt.sum (u:=Finset.univ) (fun (k : W) _ => ((coord_x k.val x y).const_mul (u t.val (i,k))).const_mul (symbol s k.val)) using 1
    apply Finset.sum_congr rfl; intro k _; ring
  · convert HasDerivAt.sum (u:=Finset.univ) (fun (k : W) _ => ((coord_y k.val x y).const_mul (u t.val (i,k))).const_mul (symbol s k.val)) using 1
    apply Finset.sum_congr rfl; intro k _; ring

/-- Every mixed spatial partial, indexed by an arbitrary word, is a jointly
continuous function of time and space. Records the derivative of each
preceding jet and uses precisely the multiplier convergence output of the
same subsequence in classical_limit. -/
theorem all_jets {a b : ℝ} (W : ℕ → Finset Mode) (u : ∀ n, ℝ → State (W n))
    (c : ∀ n, ContinuousOn (u n) (Icc a b)) (i : Comps) (φ : ℕ → ℕ) (z : Mode → Trace a b)
    (conv : ∀ (q : Mode → ℂ) (s : ℕ) (C : ℝ), (∀ k, ‖q k‖ ≤ C*growth k^s) →
      Tendsto (fun n => polynomial (u (φ n)) (c (φ n)) i (fun _ => 1) q) atTop (𝓝 (field z q))) :
    ∀ (s : List (Fin 2)) (t : Time a b) (x y : ℝ),
      HasDerivAt (fun r => jets z s (t,point r y)) (jets z (0::s) (t,point x y)) x ∧
      HasDerivAt (fun r => jets z s (t,point x r)) (jets z (1::s) (t,point x y)) y := by
  intro s t x y
  have h (l : List (Fin 2)) := conv (symbol l) l.length ((2*Real.pi)^l.length) (growth_symbol l)
  exact ⟨pass_partial _ _ _ _ (h s) (h (0::s)) t (fun r => point r y)
      (fun n r => (poly_deriv (u (φ n)) (c (φ n)) i s t r y).1) x,
    pass_partial _ _ _ _ (h s) (h (1::s)) t (fun r => point x r)
      (fun n r => (poly_deriv (u (φ n)) (c (φ n)) i s t x r).2) y⟩

private def marker (k l : Mode) : ℂ := if l=k then 1 else 0
private theorem zero_wave (k : Mode) : mFourier k 0 = 1 := by simp [mFourier,fourier_eval_zero]

private theorem finite_marker {a b : ℝ} {W : Finset Mode} (u : ℝ → State W)
    (c : ContinuousOn u (Icc a b)) (i : Comps) (k : Mode) (t : Time a b) :
    polynomial u c i (fun _ => 1) (marker k) (t,0) = trace u c i k t := by
  rw [polynomial_eval]
  simp only [zero_wave,mul_one]
  change (∑ l : W,marker k l.val * u t.val (i,l)) = extend (u t.val) i k
  by_cases hk : k ∈ W
  · rw [Finset.sum_eq_single (⟨k,hk⟩:W)]
    · simp [marker,extend,hk]
    · intro b _ ne
      have h : b.val ≠ k := fun e => ne (Subtype.ext e)
      simp [marker,h]
    · simp
  · rw [extend,dif_neg hk]
    apply Finset.sum_eq_zero; intro l _
    have h : l.val ≠ k := fun e => hk (e ▸ l.property)
    simp [marker,h]

private theorem full_marker {a b : ℝ} (z : Mode → Trace a b) (k : Mode) (t : Time a b) :
    field z (marker k) (t,0) = z k t := by
  rw [field,tsum_eq_single k (fun l h => by ext x; simp [marker,h])]
  change marker k k * (z k t*mFourier k 0) = _
  simp [marker,zero_wave]

/-- The full Frechet spatial smoothness statement for the very limit
produced by classical_limit. Its amplitudes are recovered from the uniform
field convergence by the one-frequency symbols, at the spatial origin. -/
theorem rapid_of_output {a b : ℝ} (W : ℕ → Finset Mode) (u : ∀ n, ℝ → State (W n))
    (c : ∀ n, ContinuousOn (u n) (Icc a b)) (en : Sobolev (a:=a) (b:=b) W u)
    (i : Comps) (φ : ℕ → ℕ) (z : Mode → Trace a b)
    (conv : ∀ (q : Mode → ℂ) (s : ℕ) (C : ℝ), (∀ k, ‖q k‖ ≤ C*growth k^s) →
      Tendsto (fun n => polynomial (u (φ n)) (c (φ n)) i (fun _ => 1) q) atTop (𝓝 (field z q)))
    : ∀ s : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖z k‖*growth k^s ≤ R := by
  intro s
  obtain ⟨R,hR,bound⟩ := trace_bound u c en s
  refine ⟨R,hR,fun k => ?_⟩
  rw [←le_div_iff₀ (pow_pos (growth_pos _) _)]
  apply (BoundedContinuousFunction.norm_le (div_nonneg hR (pow_nonneg (growth_pos _).le _))).mpr
  intro r
  have hh := conv (marker k) 0 1 (fun l => by by_cases hl : l=k <;> simp [marker,hl])
  have cv := (continuous_eval_const (r,(0:Space))).tendsto _ |>.comp hh
  have pp : Tendsto (fun n => trace (u (φ n)) (c (φ n)) i k r) atTop (𝓝 (z k r)) := by
    simpa only [Function.comp_def,finite_marker,full_marker] using cv
  exact le_of_tendsto (tendsto_norm.comp pp) (Eventually.of_forall (fun n =>
    ((trace (u (φ n)) (c (φ n)) i k).norm_coe_le_norm r).trans
      ((le_div_iff₀ (pow_pos (growth_pos _) _)).mpr (bound (φ n) i k))))

theorem actual_spatial_smooth {a b : ℝ} (W : ℕ → Finset Mode) (u : ∀ n, ℝ → State (W n))
    (c : ∀ n, ContinuousOn (u n) (Icc a b)) (en : Sobolev (a:=a) (b:=b) W u)
    (i : Comps) (φ : ℕ → ℕ) (z : Mode → Trace a b)
    (conv : ∀ (q : Mode → ℂ) (s : ℕ) (C : ℝ), (∀ k, ‖q k‖ ≤ C*growth k^s) →
      Tendsto (fun n => polynomial (u (φ n)) (c (φ n)) i (fun _ => 1) q) atTop (𝓝 (field z q)))
    (t : Time a b) : ContDiff ℝ Order (fun p : ℝ×ℝ => field z (fun _ => 1) (t,point p.1 p.2)) := by
  apply SmoothGalerkinLimitRegularity.space_smooth
  exact rapid_of_output W u c en i φ z conv

#print axioms actual_spatial_smooth
#print axioms all_jets
end
end Schlafli.SmoothGalerkinLimitJets