import Schlafli.FourierRawJetBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.ChartDirectionEstimate
open FourierRawJetBounds
open scoped ContDiff
noncomputable section
variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_line (f : X → E) (hf : ContDiff ℝ ∞ f) (l : ℝ → X) (v : X)
    (hl : ∀ t, HasDerivAt l v t) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun r => f (l r)) t = iteratedFDeriv ℝ k f (l t) (fun _ => v) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have eq : iteratedDeriv k (fun r => f (l r)) =
        (fun r => iteratedFDeriv ℝ k f (l r) (fun _ => v)) := funext ih
    rw [iteratedDeriv_succ,eq]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) E (fun _ => v)
    have d := ((hf.iteratedFDeriv_right (i:=k) (m:=∞) (by exact_mod_cast (show (⊤ : ℕ∞)+k≤⊤ from le_top))).differentiable (by simp) (l t)).hasFDerivAt
    have e := L.hasFDerivAt.comp_hasDerivAt t (d.comp_hasDerivAt t (hl t))
    exact e.deriv

theorem along_bound (f : X → E) (hf : ContDiff ℝ ∞ f) (l : ℝ → X) (v : X)
    (hl : ∀ t, HasDerivAt l v t) (hv : ‖v‖ ≤ 1) (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (fun r => f (l r)) t‖ ≤ ‖iteratedFDeriv ℝ k f (l t)‖ := by
  rw [along_line f hf l v hl]
  have b := (iteratedFDeriv ℝ k f (l t)).le_opNorm_mul_prod_of_le (m:=fun _ => v) (b:=fun _ => 1) (fun _ => hv)
  simpa using b

abbrev Cyl := ℝ × (ℝ × ℝ)
def xaxis : Cyl := (0,1,0)
def yaxis : Cyl := (0,0,1)
def taxis : Cyl := (1,0,0)
theorem xl (t y u : ℝ) : HasDerivAt (fun r => (t,r,y):ℝ → Cyl) xaxis u := by
  exact (hasDerivAt_const u t).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
theorem yl (t x u : ℝ) : HasDerivAt (fun r => (t,x,r):ℝ → Cyl) yaxis u := by
  exact (hasDerivAt_const u t).prodMk ((hasDerivAt_const u x).prodMk (hasDerivAt_id u))
theorem tl (x y u : ℝ) : HasDerivAt (fun r => (r,x,y):ℝ → Cyl) taxis u := by
  exact (hasDerivAt_id u).prodMk (hasDerivAt_const u (x,y))

def chartFactor (L : ℝ) := 120 * (max 1 L)^5

/-- On a fixed compact cylinder the chart spends a fixed constant, uniformly
for all perturbations. No derivative bound for the background is fed to C. -/
theorem chart_uniform (φ : X → Y) (hs : ContDiff ℝ ∞ φ) (K : Set X) (hK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {C : ℝ} (f : Y → E), Bound 5 C f → 0 ≤ C →
      ∀ k ≤ 5, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f ∘ φ) x‖ ≤ chartFactor L*C := by
  have each (i : Fin 6) := hK.exists_bound_of_continuousOn (hs.continuous_iteratedFDeriv
    (m:=i.val) (finite_le _)).continuousOn
  choose B hB using each
  let L := 1+∑ i : Fin 6, |B i|
  have one : 1 ≤ L := by dsimp [L]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨L,one,?_⟩
  intro C f hf hc k hk x hx
  apply (norm_iteratedFDeriv_comp_le hf.smooth hs (finite_le k) x (fun j hj => hf.size j (hj.trans hk) _)
    (D:=L) ?_).trans
  · have fact : (k.factorial : ℝ) ≤ 120 := by exact_mod_cast (Nat.factorial_le hk)
    have pw : L^k ≤ (max 1 L)^5 := (pow_le_pow_left₀ (zero_le_one.trans one) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
    calc
      _ = ((k.factorial:ℝ)*L^k)*C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul fact pw (pow_nonneg (zero_le_one.trans one) _) (by norm_num)) hc
  · intro j hj jk
    let i : Fin 6 := ⟨j,by omega⟩
    have hi := (hB i x hx).trans (le_abs_self _)
    have hsum := Finset.single_le_sum (fun (i : Fin 6) _ => abs_nonneg (B i)) (Finset.mem_univ i)
    have hb : ‖iteratedFDeriv ℝ j φ x‖ ≤ L := by dsimp [L]; exact hi.trans (by linarith)
    exact hb.trans ((by simpa only [pow_one] using pow_le_pow_right₀ one hj) : L ≤ L^j)

def timePart (f : Cyl → E) (p : Cyl) := fderiv ℝ f p taxis

theorem time_eq (f : Cyl → E) (h : ContDiff ℝ ∞ f) (p : Cyl) :
    deriv (fun r => f (r,p.2)) p.1 = timePart f p :=
  ((h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt _ (tl p.2.1 p.2.2 p.1)).deriv

theorem time_smooth (f : Cyl → E) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (timePart f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem time_bound (f : Cyl → E) (h : ContDiff ℝ ∞ f) (p : Cyl) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (timePart f) p‖ ≤ ‖iteratedFDeriv ℝ (k+1) f p‖ := by
  have e := norm_iteratedFDeriv_clm_apply_const (c:=taxis) (x:=p) (h.fderiv_right (m:=∞) (by simp)).contDiffAt (finite_le k)
  simpa [timePart,taxis,Prod.norm_def,norm_iteratedFDeriv_fderiv] using e

#print axioms chart_uniform
#print axioms along_bound
end
end Schlafli.ChartDirectionEstimate
