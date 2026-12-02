import Schlafli.FourDimAnalyticSlice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Solving for the pure time derivatives in the analytic Cauchy problem.
The ten right-hand sides use no pure time derivative of F or u. -/
namespace Conformal49.CKNormalForm
noncomputable section
open scoped Topology

abbrev I := Fin 4
abbrev A := Fin 3
abbrev Y := Fin 9
def time : I := 3
def spatial (a : A) : I := a.castSucc

/-- Independent jet coordinates. The first index of every supplied second derivative
of either unknown is spatial. Second derivatives of the prescribed metric are unrestricted. -/
structure Jet (S : Type*) where
  u : S
  du : I → S
  ddu : A → I → S
  dF : I → Y → S
  ddF : A → I → Y → S
  g : I → I → S
  dg : I → I → I → S
  ddg : I → I → I → I → S

def h (j : Jet ℝ) (i k : I) := Real.exp (2*j.u) * j.g i k

def h1 (j : Jet ℝ) (i k v : I) :=
  Real.exp (2*j.u) * (j.dg i k v + 2*j.du v*j.g i k)

def h2 (j : Jet ℝ) (i k v w : I) (uVW : ℝ) :=
  Real.exp (2*j.u) * (j.ddg i k v w + 2*j.du v*j.dg i k w +
    2*j.du w*j.dg i k v + (4*j.du v*j.du w + 2*uVW)*j.g i k)

/-- The second evolution equation, with its u_tt coefficient isolated. -/
def secondRhs (j : Jet ℝ) (a b : A) (utt : ℝ) :=
  let i := spatial a
  let k := spatial b
  (∑ l, j.ddF a time l * j.ddF b time l) +
    (h2 j k time i time (j.ddu a time) + h2 j i time k time (j.ddu b time) -
      h2 j i k time time utt - h2 j time time i k (j.ddu a k)) / 2

theorem isolate_pure_time (j : Jet ℝ) (a b : A) (utt : ℝ) :
    secondRhs j a b utt = secondRhs j a b 0 - h j (spatial a) (spatial b) * utt := by
  unfold secondRhs h2 h
  dsimp only
  ring

def rows (j : Jet ℝ) : Matrix (Fin 10) (Fin 10) ℝ := fun r c =>
  if hr : r.val < 4 then
    if hc : c.val < 9 then j.dF ⟨r.val,hr⟩ ⟨c.val,hc⟩ else 0
  else
    let ab := Schlafli.FourDimSeed.slots ⟨r.val-4, by omega⟩
    if hc : c.val < 9 then j.ddF ab.1 (spatial ab.2) ⟨c.val,hc⟩
    else h j (spatial ab.1) (spatial ab.2)

def rhs (j : Jet ℝ) (r : Fin 10) : ℝ :=
  if hr : r.val < 4 then
    let i : I := ⟨r.val,hr⟩
    h1 j time i time - h1 j time time i / 2
  else
    let ab := Schlafli.FourDimSeed.slots ⟨r.val-4, by omega⟩
    secondRhs j ab.1 ab.2 0

def regularMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := A.det ≠ 0

def cramerSolve {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :=
  A.det⁻¹ • Matrix.cramer A b

/-- A locally analytic formula for (F_tt,u_tt) on the noncharacteristic jet chart. -/
def solve (j : Jet ℝ) : Fin 10 → ℝ := cramerSolve (rows j) (rhs j)

theorem solve_equations (j : Jet ℝ) (hd : (rows j).det ≠ 0) :
    (rows j).mulVec (solve j) = rhs j := by
  rw [solve, cramerSolve, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analytic_solve {n : ℕ} (A : E → Matrix (Fin n) (Fin n) ℝ)
    (b : E → Fin n → ℝ) {x : E}
    (entries : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (vec : ∀ i, AnalyticAt ℝ (fun y => b y i) x) (nonzero : regularMatrix (A x)) :
    AnalyticAt ℝ (fun y => cramerSolve (A y) (b y)) x := by
  have detA (B : E → Matrix (Fin n) (Fin n) ℝ)
      (ent : ∀ i j, AnalyticAt ℝ (fun y => B y i j) x) :
      AnalyticAt ℝ (fun y => (B y).det) x := by
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_sum _ (fun s _ => analyticAt_const.mul
      (Finset.analyticAt_prod _ (fun i _ => ent (s i) i)))
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℝ (fun y => (A y).det⁻¹ * Matrix.cramer (A y) (b y) i) x
  simp_rw [Matrix.cramer_apply]
  apply ((detA _ entries).fun_inv nonzero).mul
  apply detA
  intro r c
  by_cases he : c = i
  · simpa [Matrix.updateCol_apply, he] using vec r
  · simpa [Matrix.updateCol_apply, he] using entries r c

/-- Analyticity in any analytic family of the independent jets (including their own coordinate chart). -/
theorem solve_analytic (J : E → Jet ℝ) {x : E}
    (hu : AnalyticAt ℝ (fun y => (J y).u) x)
    (hdu : ∀ i, AnalyticAt ℝ (fun y => (J y).du i) x)
    (hu2 : ∀ a i, AnalyticAt ℝ (fun y => (J y).ddu a i) x)
    (hdF : ∀ i l, AnalyticAt ℝ (fun y => (J y).dF i l) x)
    (hF2 : ∀ a i l, AnalyticAt ℝ (fun y => (J y).ddF a i l) x)
    (hg : ∀ i k, AnalyticAt ℝ (fun y => (J y).g i k) x)
    (hdg : ∀ i k v, AnalyticAt ℝ (fun y => (J y).dg i k v) x)
    (hg2 : ∀ i k v w, AnalyticAt ℝ (fun y => (J y).ddg i k v w) x)
    (hd : regularMatrix (rows (J x))) : AnalyticAt ℝ (fun y => solve (J y)) x := by
  have ex : AnalyticAt ℝ (fun y => Real.exp (2*(J y).u)) x :=
    analyticAt_rexp.comp (analyticAt_const.mul hu)
  have ah (i k) : AnalyticAt ℝ (fun y => h (J y) i k) x := ex.mul (hg i k)
  have a1 (i k v) : AnalyticAt ℝ (fun y => h1 (J y) i k v) x := by
    unfold h1
    exact ex.mul ((hdg i k v).add ((analyticAt_const.mul (hdu v)).mul (hg i k)))
  have a2 (i k v w) (f : E → ℝ) (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun y => h2 (J y) i k v w (f y)) x := by
    unfold h2
    apply ex.mul
    exact (((hg2 i k v w).add ((analyticAt_const.mul (hdu v)).mul (hdg i k w))).add
      ((analyticAt_const.mul (hdu w)).mul (hdg i k v))).add
      ((((analyticAt_const.mul (hdu v)).mul (hdu w)).add (analyticAt_const.mul hf)).mul (hg i k))
  have ast (a b) : AnalyticAt ℝ (fun y => secondRhs (J y) a b 0) x := by
    unfold secondRhs
    dsimp only
    apply AnalyticAt.add (Finset.analyticAt_sum _ (fun l _ => (hF2 a time l).mul (hF2 b time l)))
    exact ((((a2 _ _ _ _ _ (hu2 a time)).add (a2 _ _ _ _ _ (hu2 b time))).sub
      (a2 _ _ _ _ _ analyticAt_const)).sub (a2 _ _ _ _ _ (hu2 a (spatial b)))).div
        analyticAt_const (by norm_num)
  have mat (i j) : AnalyticAt ℝ (fun y => rows (J y) i j) x := by
    unfold rows
    split <;> split
    · exact hdF _ _
    · exact analyticAt_const
    · exact hF2 _ _ _
    · exact ah _ _
  have vec (i) : AnalyticAt ℝ (fun y => rhs (J y) i) x := by
    unfold rhs
    split
    · exact (a1 _ _ _).sub ((a1 _ _ _).div analyticAt_const (by norm_num))
    · exact ast _ _
  let A₀ : E → Matrix (Fin 10) (Fin 10) ℝ := fun y => rows (J y)
  let b₀ : E → Fin 10 → ℝ := fun y => rhs (J y)
  have hn : regularMatrix (A₀ x) := hd
  have hm (i j) : AnalyticAt ℝ (fun y => A₀ y i j) x := mat i j
  have hv (i) : AnalyticAt ℝ (fun y => b₀ y i) x := vec i
  exact analytic_solve A₀ b₀ hm hv hn

end
end Conformal49.CKNormalForm
