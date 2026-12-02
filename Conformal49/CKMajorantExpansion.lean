import Conformal49.CKMajorant
import Mathlib.Analysis.SpecificLimits.Normed

/-! Positive space-time Taylor coefficients of the Cauchy majorant. -/
namespace Conformal49.CKMajorant
noncomputable section

def term (a : ℝ) (n : ℕ) : ℝ := catalan n * a^n
def G (a : ℝ) := ∑' n, term a n

private theorem term_bound (a : ℝ) (n : ℕ) :
    ‖term a n‖ ≤ (4*|a|)^n := by
  have h : (catalan n : ℝ) ≤ 4^n := by exact_mod_cast cat_bound n
  simp only [term,norm_mul,Real.norm_natCast,norm_pow,Real.norm_eq_abs,mul_pow]
  simpa only [Nat.abs_cast] using mul_le_mul_of_nonneg_right h (pow_nonneg (abs_nonneg a) n)

theorem summable_catalan {a : ℝ} (h : 4*|a| < 1) :
    Summable (fun n => ‖term a n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) (term_bound a)
    (summable_geometric_of_lt_one (by positivity) h)

theorem generating_equation {a : ℝ} (h : 4*|a| < 1) : G a = 1 + a * (G a)^2 := by
  have habs := summable_catalan h
  have conv := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs
  have coefficient (n : ℕ) :
      a * ∑ q ∈ Finset.antidiagonal n, term a q.1 * term a q.2 = term a (n+1) := by
    rw [term,catalan_succ',Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have e := Finset.mem_antidiagonal.mp hq
    simp only [term,Nat.cast_mul,pow_succ]
    rw [← e,pow_add]
    ring
  calc
    G a = 1 + ∑' n, term a (n+1) := by
      simpa [G,term] using habs.of_norm.tsum_eq_zero_add
    _ = 1 + a * (G a)^2 := by
      simp_rw [← coefficient]
      rw [tsum_mul_left, sq, G, conv]

theorem generating_bound {a : ℝ} (ha : 4*|a| ≤ 1/2) : |G a| ≤ 2 := by
  have sm := summable_catalan (lt_of_le_of_lt ha (by norm_num))
  calc
    |G a| ≤ ∑' n, ‖term a n‖ := norm_tsum_le_tsum_norm sm
    _ ≤ ∑' n : ℕ, ((1:ℝ)/2)^n :=
      sm.tsum_le_tsum (fun n => (term_bound a n).trans (pow_le_pow_left₀ (by positivity) ha n))
        hasSum_geometric_two.summable
    _ = _ := hasSum_geometric_two.tsum_eq

/-- The square root picks the convergent Catalan branch on a two-sided neighborhood.
This also determines every coefficient in the time variable. -/
theorem time_expansion {c z t : ℝ} (hc : 0 < c) (hz : z < 1)
    (hsmall : 4*|c*t/(1-z)^2| < 1/2) :
    HasSum (fun n => t/(1-z) * term (c*t/(1-z)^2) n) (U c z t) := by
  let a := c*t/(1-z)^2
  let w := t/(1-z)*G a
  have h : 4*|a| < 1/2 := hsmall
  have hz' : 0 < 1-z := by linarith
  have ha : 4*|a| < 1 := lt_trans h (by norm_num)
  have hg := generating_equation ha
  have hg2 := generating_bound h.le
  have prod : 2*a*G a < 1 := calc
    2*a*G a ≤ |2*a*G a| := le_abs_self _
    _ = 2 * |a| * |G a| := by simp [abs_mul]
    _ ≤ 2 * |a| * 2 := mul_le_mul_of_nonneg_left hg2 (by positivity)
    _ < 1 := by linarith
  have linear : 1-z-2*c*w = (1-z)*(1-2*a*G a) := by
    dsimp [w,a]; field_simp [hz'.ne']; ring
  have positive : 0 < 1-z-2*c*w := by rw [linear]; exact mul_pos hz' (by linarith)
  have fixpt : (1-z)*w - c*w^2 = t := by
    dsimp [w]
    dsimp [a] at hg ⊢
    field_simp [hz'.ne'] at hg ⊢
    linear_combination t * hg
  have sqn : (1-z-2*c*w)^2 = disc c z t := by
    unfold disc
    linear_combination -4*c*fixpt
  have eq : U c z t = w := by
    unfold U
    rw [← sqn, Real.sqrt_sq positive.le]
    field_simp [hc.ne']
  rw [eq]
  exact (summable_catalan ha).of_norm.hasSum.mul_left _

/-- At time power n+1, these are the nonnegative Taylor coefficients in
the collective spatial variable z. Substitution z = x₁ + ⋯ + x_d preserves
coefficientwise nonnegativity. -/
def coefficient (c : ℝ) (n k : ℕ) : ℝ :=
  (catalan n : ℝ) * c^n * (Nat.choose (k+2*n) (2*n) : ℝ)

theorem coefficient_nonneg {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) : 0 ≤ coefficient c n k := by
  unfold coefficient
  positivity

theorem space_expansion {c z t : ℝ} (hz : |z| < 1) (n : ℕ) :
    HasSum (fun k => coefficient c n k * t^(n+1) * z^k)
      (t/(1-z) * term (c*t/(1-z)^2) n) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (2*n)
    (show ‖z‖ < 1 from hz)).mul_left ((catalan n:ℝ)*c^n*t^(n+1))
  convert h using 1
  · funext k; unfold coefficient; ring
  · have h1 : 1-z ≠ 0 := by have := (abs_lt.mp hz).2; linarith
    rw [term,div_pow,mul_pow,← pow_mul,pow_succ (1-z)]
    field_simp [h1]
    ring

/-- Absolute convergence on a concrete polydisk. The second index groups terms
of a fixed spatial degree; z may be the sum of absolute spatial coordinates. -/
theorem absolute_convergence {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f : ℕ × ℕ → V) {c z t : ℝ} (hc : 0 < c) (hz : |z| < 1)
    (ht : 4 * |c * |t| / (1-|z|)^2| < 1/2)
    (hf : ∀ q : ℕ × ℕ,
      ‖f q‖ ≤ coefficient c q.1 q.2 * |t|^(q.1+1) * |z|^q.2) :
    Summable (fun q => ‖f q‖) ∧ Summable f := by
  let b := fun q : ℕ × ℕ => coefficient c q.1 q.2 * |t|^(q.1+1) * |z|^q.2
  have hb : 0 ≤ b := fun q => (norm_nonneg _).trans (hf q)
  have space (n : ℕ) := space_expansion (c:=c) (z:=abs z) (t:=abs t) (by simpa using hz) n
  have time := time_expansion (t:=abs t) hc hz ht
  have sm : Summable b := by
    apply (summable_prod_of_nonneg hb).2
    refine ⟨fun n => (space n).summable, ?_⟩
    simpa only [b,funext (fun n => (space n).tsum_eq)] using time.summable
  have ab := Summable.of_nonneg_of_le (fun q => norm_nonneg _) hf sm
  exact ⟨ab,ab.of_norm⟩

/-- The actual scalar majorant on space-time for d spatial variables. -/
def M {d : ℕ} (c : ℝ) (p : (Fin d → ℝ) × ℝ) := U c (∑ i, p.1 i) p.2

theorem analyticM {d : ℕ} {c : ℝ} {p : (Fin d → ℝ) × ℝ}
    (h : 0 < disc c (∑ i, p.1 i) p.2) : AnalyticAt ℝ (M c) p := by
  have space : AnalyticAt ℝ (fun y : (Fin d → ℝ) × ℝ => ∑ i, y.1 i) p := by
    apply Finset.analyticAt_sum
    intro i _
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt.analyticAt
  exact (analyticU c (p:=(∑ i, p.1 i,p.2)) h).comp
    (f:=fun y : (Fin d → ℝ) × ℝ => (∑ i, y.1 i,y.2))
    (space.prod (contDiff_snd.contDiffAt.analyticAt))

theorem spatial_direction {d : ℕ} {c t : ℝ} {x : Fin d → ℝ} (i : Fin d)
    (h : 0 < disc c (∑ j, x j) t) :
    deriv (fun s : ℝ => M c (x + s • (Pi.single i 1 : Fin d → ℝ),t)) 0 =
      deriv (fun z => U c z t) (∑ j, x j) := by
  classical
  have curve : (fun s : ℝ => M c (x + s • (Pi.single i 1 : Fin d → ℝ),t)) =
      (fun z => U c z t) ∘ (fun s => (∑ j, x j) + s) := by
    funext s
    simp [M,Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_ite]
  let z := ∑ j, x j
  have sm : DifferentiableAt ℝ (fun u => U c u t) z :=
    ((analyticU c (p:=(z,t)) h).comp (f:=fun s : ℝ => (s,t))
      (analyticAt_id.prod analyticAt_const)).differentiableAt
  rw [curve]
  have dz : HasDerivAt (fun s : ℝ => z+s) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add z
  have hu : HasDerivAt (fun u => U c u t) (deriv (fun u => U c u t) z) (z+0) := by
    simpa using sm.hasDerivAt
  simpa [z] using (hu.comp 0 dz).deriv

/-- All spatial derivatives in the normalized system occur on a genuine
analytic function of the d+1 independent coordinates. -/
theorem multidimensional_equation {d : ℕ} {b : ℝ} (hb : 0 < b)
    (x : Fin d → ℝ) (t : ℝ) (h : 0 < disc (((d:ℝ)+1)*b/2) (∑ i, x i) t) :
    let c := ((d:ℝ)+1)*b/2
    (1-(∑ i, x i)-b*M c (x,t)) * deriv (fun s => M c (x,s)) t =
      1+b*∑ i : Fin d, deriv (fun s : ℝ => M c (x+s • (Pi.single i 1 : Fin d → ℝ),t)) 0 := by
  dsimp only
  simp_rw [spatial_direction _ h]
  simpa [M,mul_assoc,mul_left_comm,mul_comm] using
    (majorant_equation hb (d:=(d:ℝ)) (by positivity) h)

end
end Conformal49.CKMajorant
#print axioms Conformal49.CKMajorant.time_expansion
#print axioms Conformal49.CKMajorant.space_expansion
#print axioms Conformal49.CKMajorant.absolute_convergence
#print axioms Conformal49.CKMajorant.multidimensional_equation

