import Schlafli.SeeleyPartial
import Schlafli.SeeleyIntervalOperator

namespace Schlafli.SeeleyNormalJets
open SeeleyExtension SeeleyInterval SeeleyParameters SeeleyMoments Set
open scoped ContDiff
noncomputable section
variable (X E : Type*) [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All normal jets of a function with transverse parameters. -/
structure Jet where
  v : ℕ → X → ℝ → E
  cont : ∀ k, Continuous (fun z : X × ℝ => v k z.1 z.2)
  bounded : ∀ k, ∃ A : ℝ, ∀ x y, ‖v k x y‖ ≤ A
  deriv : ∀ k x y, HasDerivAt (v k x) (v (k+1) x y) y

variable {X E}

def Jet.shift (f : Jet X E) : Jet X E where
  v k := f.v (k+1)
  cont k := f.cont (k+1)
  bounded k := f.bounded (k+1)
  deriv k := f.deriv (k+1)

def Jet.add (f g : Jet X E) : Jet X E where
  v k x y := f.v k x y + g.v k x y
  cont k := (f.cont k).add (g.cont k)
  bounded k := by
    obtain ⟨A,a⟩ := f.bounded k; obtain ⟨B,b⟩ := g.bounded k
    exact ⟨A+B,fun x y => (norm_add_le _ _).trans (add_le_add (a x y) (b x y))⟩
  deriv k x y := (f.deriv k x y).add (g.deriv k x y)

def Jet.reflect (f : Jet X E) : Jet X E where
  v k x y := (-1:ℝ)^k • f.v k x (1-y)
  cont k := ((f.cont k).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).const_smul _
  bounded k := by
    obtain ⟨A,b⟩ := f.bounded k; refine ⟨A,fun x y => ?_⟩
    simpa using (norm_smul_le ((-1:ℝ)^k) (f.v k x (1-y))).trans (by simpa using b x (1-y))
  deriv k x y := by
    have p : HasDerivAt (fun t : ℝ => 1-t) (-1) y := by
      simpa using (hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)
    simpa only [Function.comp_def,pow_succ,smul_smul] using
      ((f.deriv k x (1-y)).scomp y p).const_smul ((-1:ℝ)^k)

def products (n : ℕ) (a : Jet X ℝ) (f : Jet X E) : X → ℝ → E :=
  match n with
  | 0 => fun x y => a.v 0 x y • f.v 0 x y
  | n+1 => fun x y => products n a.shift f x y + products n a f.shift x y

private theorem products_cont (n : ℕ) (a : Jet X ℝ) (f : Jet X E) :
    Continuous (fun z : X × ℝ => products n a f z.1 z.2) := by
  induction n generalizing a f with
  | zero => exact (a.cont 0).smul (f.cont 0)
  | succ n ih => exact (ih a.shift f).add (ih a f.shift)

private theorem products_bound (n : ℕ) (a : Jet X ℝ) (f : Jet X E) :
    ∃ A : ℝ, ∀ x y, ‖products n a f x y‖ ≤ A := by
  induction n generalizing a f with
  | zero =>
    obtain ⟨A,ba⟩ := a.bounded 0; obtain ⟨B,bb⟩ := f.bounded 0
    exact ⟨A*B,fun x y => (norm_smul_le _ _).trans
      (mul_le_mul (ba x y) (bb x y) (norm_nonneg _) ((norm_nonneg _).trans (ba x y)))⟩
  | succ n ih =>
    obtain ⟨A,ba⟩ := ih a.shift f; obtain ⟨B,bb⟩ := ih a f.shift
    exact ⟨A+B,fun x y => (norm_add_le _ _).trans (add_le_add (ba x y) (bb x y))⟩

private theorem products_deriv (n : ℕ) (a : Jet X ℝ) (f : Jet X E) (x : X) (y : ℝ) :
    HasDerivAt (products n a f x) (products (n+1) a f x y) y := by
  induction n generalizing a f with
  | zero => simpa only [products,Jet.shift,add_comm] using (a.deriv 0 x y).smul (f.deriv 0 x y)
  | succ n ih =>
    exact (ih a.shift f).add (ih a f.shift)

def Jet.smul (a : Jet X ℝ) (f : Jet X E) : Jet X E where
  v n := products n a f
  cont n := products_cont n a f
  bounded n := products_bound n a f
  deriv n := products_deriv n a f

def scalar (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) : Jet X ℝ where
  v k _ y := iteratedDeriv k w y
  cont k := (hw.continuous_iteratedDeriv k (order k).le).comp continuous_snd
  bounded k := by
    obtain ⟨A,b⟩ := jet_bound hw hc k; exact ⟨A,fun _ => b⟩
  deriv k _ y := by
    rw [iteratedDeriv_succ]; exact (hw.differentiable_iteratedDeriv k (order k) y).hasDerivAt

private theorem cutSupport (w : ℝ → ℝ) (h : ∀ x, x ≤ -1 ∨ 1 ≤ x → w x = 0) : HasCompactSupport w := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro x hx; by_contra hn; simp only [Set.mem_Icc,not_and_or,not_le] at hn
  exact hx (h x (hn.imp le_of_lt le_of_lt))

variable [CompleteSpace E]

def Jet.half (f : Jet X E) : Jet X E where
  v k x y := glued (f.v k x) k y
  cont k := by
    obtain ⟨A,b⟩ := f.bounded k
    have r : Continuous (fun z : X × ℝ => reflected (f.v k z.1) k z.2) := by
      apply continuous_tsum _ ((absolute_moments k).mul_right A)
        (fun n z => row_norm _ _ _ _ (fun _ _ => b _ _))
      intro n; apply continuous_finset_sum; intro j _
      exact ((f.cont k).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).const_smul _
    apply Continuous.if _ (f.cont k) r
    intro z hz
    have h : z.2=0 := frontier_Ici_subset 0
      ((continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ)).frontier_preimage_subset (Ici 0) hz)
    change f.v k z.1 z.2 = reflected (f.v k z.1) k z.2
    rw [h,seam]
  bounded k := by
    obtain ⟨A,b⟩ := f.bounded k
    refine ⟨max A (∑' n,B k n*A),fun x y => ?_⟩
    by_cases h : 0 ≤ y
    · rw [glued,if_pos h]; exact (b x y).trans (le_max_left _ _)
    · rw [glued,if_neg h,reflected]
      have sm := (absolute_moments k).mul_right A
      have bd (n : ℕ) := row_norm (f.v k x) k n y (fun _ _ => b _ _)
      have s := Summable.of_nonneg_of_le (fun n => norm_nonneg (row (f.v k x) k n y)) bd sm
      exact (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum bd sm).trans (le_max_right _ _))
  deriv k x y := by
    obtain ⟨A,b⟩ := f.bounded k; obtain ⟨D,d⟩ := f.bounded (k+1)
    exact glued_derivative (f.deriv k x) (b x) (d x) k y

def Jet.full (f : Jet X E) : Jet X E :=
  let a := scalar (X:=X) left leftSmooth (cutSupport _ (fun x h => (cutAway x h).1))
  let b := scalar (X:=X) right rightSmooth (cutSupport _ (fun x h => (cutAway x h).2))
  (a.smul f).half.add ((b.smul f.reflect).half.reflect)

theorem Jet.full_zero (f : Jet X E) (x : X) (y : ℝ) :
    f.full.v 0 x y = interval (f.v 0 x) y := by
  simp only [Jet.full,Jet.add,Jet.half,Jet.smul,products,scalar,Jet.reflect,iteratedDeriv_zero,pow_zero,one_smul]
  rfl

theorem Jet.full_normal (f : Jet X E) (k : ℕ) (x : X) :
    iteratedDeriv k (interval (f.v 0 x)) = f.full.v k x := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; funext y; exact (f.full_zero x y).symm
  | succ k ih => rw [iteratedDeriv_succ,ih]; funext y; exact (f.full.deriv k x y).deriv

#print axioms Jet.full_normal
end
end Schlafli.SeeleyNormalJets
