import Conformal49.Lower.Words
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Ordinary symmetric partial derivatives in four coordinates, with a polynomial
right inverse to the jet evaluation. All coefficients are ordinary derivatives. -/
namespace Conformal49.Sharpness
open Set Filter DirectionalJetWords
open scoped ContDiff Topology BigOperators
noncomputable section
abbrev E := Fin 4 → ℝ
abbrev SmoothOrder := ((⊤ : ℕ∞) : WithTop ℕ∞)
def e (i : Fin 4) : E := Pi.single i 1
def W (s : List (Fin 4)) (f : E → ℝ) := word (s.map e) f
abbrev J (k : ℕ) := (a : Fin (k+1)) × (b : Fin (k+1-a.val)) × (c : Fin (k+1-a.val-b.val)) × Fin (k+1-a.val-b.val-c.val)
def letters {k : ℕ} (u : J k) : List (Fin 4) :=
  List.replicate u.1.val 0 ++ List.replicate u.2.1.val 1 ++ List.replicate u.2.2.1.val 2 ++ List.replicate u.2.2.2.val 3

theorem counts (s : List (Fin 4)) : s.count 0 + s.count 1 + s.count 2 + s.count 3 = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => fin_cases i <;> simp [List.count_cons] at * <;> omega

def index {k : ℕ} (s : List (Fin 4)) (h : s.length ≤ k) : J k := by
  have ht := counts s
  exact ⟨⟨s.count 0, by omega⟩, ⟨s.count 1, by dsimp; omega⟩, ⟨s.count 2, by dsimp; omega⟩, ⟨s.count 3, by dsimp; omega⟩⟩

theorem perm_index {k : ℕ} (s : List (Fin 4)) (h : s.length ≤ k) :
    s.Perm (letters (index s h)) := by
  apply List.perm_iff_count.mpr
  intro i
  fin_cases i <;> simp [letters,index,List.count_replicate]

theorem letters_length {k : ℕ} (u : J k) : (letters u).length ≤ k := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := u
  change b < k + 1 - a at hb
  change c < k + 1 - a - b at hc
  change d < k + 1 - a - b - c at hd
  simpa only [letters,List.length_append,List.length_replicate] using (show a+b+c+d ≤ k by omega)

theorem W_congr {U : Set E} (op : IsOpen U) {f g : E → ℝ} (eq : EqOn f g U)
    (s : List (Fin 4)) : EqOn (W s f) (W s g) U := by
  induction s with
  | nil => exact eq
  | cons i s ih => exact dir_congr op ih (e i)

theorem W_sum {α : Type*} (t : Finset α) (f : α → E → ℝ) {U : Set E}
    (op : IsOpen U) (h : ∀ a ∈ t, ContDiffOn ℝ ∞ (f a) U) (s : List (Fin 4)) :
    EqOn (W s (fun x => ∑ a ∈ t, f a x)) (fun x => ∑ a ∈ t, W s (f a) x) U := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons i s ih =>
    intro x hx
    change dir (e i) (W s (fun x => ∑ a ∈ t, f a x)) x = _
    rw [dir_congr op ih (e i) hx]
    have hd (a) (ha : a ∈ t) : DifferentiableAt ℝ (W s (f a)) x :=
      ((word_smooth op (h a ha) _).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y => ∑ a ∈ t, W s (f a) y) x (e i) = _
    rw [(HasFDerivAt.sum fun a ha => (hd a ha).hasFDerivAt).fderiv]
    simp [W,dir,ContinuousLinearMap.sum_apply]

theorem W_const_mul (c : ℝ) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (s : List (Fin 4)) :
    W s (fun x => c * f x) = fun x => c * W s f x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change dir (e i) (W s (fun x => c * f x)) x = _
    rw [ih]
    have hd : DifferentiableAt ℝ (W s f) x := (contDiffOn_univ.mp (word_smooth isOpen_univ hf.contDiffOn (s.map e))).differentiable (by simp) x
    change fderiv ℝ (fun x => c * W s f x) x (e i) = _
    rw [(hd.hasFDerivAt.const_mul c).fderiv]
    rfl

/-- A factorial-normalized power. -/
def pw (n : ℕ) (x : ℝ) := x^n / (n.factorial : ℝ)
theorem pw_smooth {r : WithTop ℕ∞} (n : ℕ) : ContDiff ℝ r (pw n) :=
  (contDiff_id.pow n).div_const _
theorem pw_succ (n : ℕ) (x : ℝ) : HasDerivAt (pw (n+1)) (pw n x) x := by
  have h := ((hasDerivAt_pow (n+1) x).div_const (((n+1).factorial : ℕ) : ℝ))
  convert h using 1
  dsimp [pw]
  rw [Nat.factorial_succ,Nat.cast_mul]
  push_cast
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  try simp only [Nat.add_sub_cancel]
  field_simp
  <;> ring

def basisFn (a b c d : ℕ) (x : E) := pw a (x 0) * pw b (x 1) * pw c (x 2) * pw d (x 3)
theorem basis_smooth {r : WithTop ℕ∞} (a b c d : ℕ) : ContDiff ℝ r (basisFn a b c d) :=
  ((((pw_smooth a).comp (contDiff_apply ℝ ℝ 0)).mul
    ((pw_smooth b).comp (contDiff_apply ℝ ℝ 1))).mul ((pw_smooth c).comp (contDiff_apply ℝ ℝ 2))).mul ((pw_smooth d).comp (contDiff_apply ℝ ℝ 3))

def pd (n : ℕ) (x : ℝ) := match n with | 0 => 0 | m+1 => pw m x
theorem pw_deriv (n : ℕ) (x : ℝ) : HasDerivAt (pw n) (pd n x) x := by
  cases n with
  | zero => change HasDerivAt (fun y : ℝ => y^0 / ((0:ℕ).factorial:ℝ)) 0 x; simpa using (hasDerivAt_const x (1:ℝ))
  | succ n => exact pw_succ n x

theorem basis_step (i : Fin 4) (a b c d : ℕ) (x : E) :
    dir (e i) (basisFn a b c d) x =
    (if i=0 then pd a (x 0)*pw b (x 1)*pw c (x 2)*pw d (x 3) else 0) +
    (if i=1 then pw a (x 0)*pd b (x 1)*pw c (x 2)*pw d (x 3) else 0) +
    (if i=2 then pw a (x 0)*pw b (x 1)*pd c (x 2)*pw d (x 3) else 0) +
    (if i=3 then pw a (x 0)*pw b (x 1)*pw c (x 2)*pd d (x 3) else 0) := by
  have hh (n : ℕ) (j : Fin 4) := (pw_deriv n (x j)).comp_hasFDerivAt x (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) j).hasFDerivAt
  change fderiv ℝ (fun y : E => pw a (y 0) * pw b (y 1) * pw c (y 2) * pw d (y 3)) x (e i) = _
  have h := ((((hh a 0).mul (hh b 1)).mul (hh c 2)).mul (hh d 3)).fderiv
  simp only [Function.comp_apply,ContinuousLinearMap.proj_apply] at h
  rw [h]
  fin_cases i <;> simp [e,Pi.single_apply,ContinuousLinearMap.smulRight_apply,Function.comp_def] <;> ring

def atIndex {k : ℕ} (u : J k) := basisFn u.1.val u.2.1.val u.2.2.1.val u.2.2.2.val
theorem W_append (s t : List (Fin 4)) (f : E → ℝ) :
    W (s++t) f = W s (W t f) := by simp [W,word_append]

theorem W_zero (s : List (Fin 4)) : W s (fun _ => (0:ℝ)) = fun _ => 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => change dir (e i) (W s _) = _; rw [ih]; funext x; simp [dir]

theorem basis_extract (s : List (Fin 4)) (a b c d : ℕ) :
    W s (basisFn a b c d) 0 = if s.count 0=a ∧ s.count 1=b ∧ s.count 2=c ∧ s.count 3=d then 1 else 0 := by
  induction s using List.reverseRecOn generalizing a b c d with
  | nil =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [W,basisFn,pw]
  | append_singleton s i ih =>
    rw [W_append]
    change W s (dir (e i) (basisFn a b c d)) 0 = _
    have step := funext (basis_step i a b c d)
    rw [step]
    fin_cases i
    · cases a <;> simp [pd,List.count_append,List.count_cons,W_zero] <;> exact ih _ _ _ _
    · cases b <;> simp [pd,List.count_append,List.count_cons,W_zero] <;> exact ih _ _ _ _
    · cases c <;> simp [pd,List.count_append,List.count_cons,W_zero] <;> exact ih _ _ _ _
    · cases d <;> simp [pd,List.count_append,List.count_cons,W_zero] <;> exact ih _ _ _ _

def polynomial {k : ℕ} (v : J k → ℝ) (x : E) : ℝ := ∑ u, v u * atIndex u x
theorem poly_smooth {r : WithTop ℕ∞} {k : ℕ} (v : J k → ℝ) : ContDiff ℝ r (polynomial v) :=
  ContDiff.sum fun u _ => contDiff_const.mul (basis_smooth _ _ _ _)

theorem poly_extract {k : ℕ} (v : J k → ℝ) (u : J k) : W (letters u) (polynomial v) 0 = v u := by
  classical
  unfold polynomial
  rw [W_sum Finset.univ (fun a x => v a * atIndex a x) isOpen_univ (fun a _ => (contDiff_const.mul (basis_smooth _ _ _ _)).contDiffOn) (letters u) (mem_univ (0:E))]
  have one (a : J k) : W (letters u) (fun x => v a * atIndex a x) 0 =
      if u=a then v a else 0 := by
    rw [W_const_mul (v a) (atIndex a) (basis_smooth _ _ _ _) (letters u)]
    simp only [atIndex,basis_extract,letters,List.count_append,List.count_replicate]
    by_cases hu : u=a
    · subst a; simp
    · have hh : ¬(u.1.val=a.1.val ∧ u.2.1.val=a.2.1.val ∧ u.2.2.1.val=a.2.2.1.val ∧ u.2.2.2.val=a.2.2.2.val) := by
        obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩,⟨m,hm⟩⟩ := u
        obtain ⟨⟨i',hi'⟩,⟨j',hj'⟩,⟨l',hl'⟩,⟨m',hm'⟩⟩ := a
        rintro ⟨h1,h2,h3,h4⟩
        change i=i' at h1; change j=j' at h2; change l=l' at h3; change m=m' at h4
        subst i'; subst j'; subst l'; subst m'; exact hu rfl
      simp [hu,hh]
  simp_rw [one]
  simp

end
end Conformal49.Sharpness
