import Conformal49.CKNormalForm
import Mathlib.Data.Matrix.Rank

/-! The affine Gram correction in the induction of Long, Theorem 3.1.
The columns need only be independent; the number of ambient coordinates
can exceed the number of constraints. -/
namespace Conformal49.LongGram
noncomputable section
open Filter
open scoped Topology

variable {m n : ℕ}
abbrev Frame (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

def gram (A : Frame m n) := A.transpose * A

theorem regular (A : Frame m n) (h : Function.Injective A.mulVec) :
    (gram A).det ≠ 0 := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr h
  have hg : LinearMap.ker (gram A).mulVecLin = ⊥ :=
    (Matrix.ker_mulVecLin_transpose_mul_self A).trans hker
  have hinj : Function.Injective (gram A).mulVec := LinearMap.ker_eq_bot.mp hg
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hv (hinj (he.trans (Matrix.mulVec_zero _).symm))

/-- Column j of the right inverse is the correction for the jth unit datum. -/
def liftMatrix (A : Frame m n) : Frame m n := fun k j =>
  (A.mulVec (CKNormalForm.cramerSolve (gram A) (Pi.single j 1))) k

theorem right_inverse (A : Frame m n) (h : (gram A).det ≠ 0) :
    A.transpose * liftMatrix A = 1 := by
  ext i j
  change (A.transpose.mulVec (A.mulVec
    (CKNormalForm.cramerSolve (gram A) (Pi.single j 1)))) i = _
  rw [Matrix.mulVec_mulVec]
  change ((gram A).mulVec (CKNormalForm.cramerSolve (gram A) (Pi.single j 1))) i = _
  rw [CKNormalForm.cramerSolve, Matrix.mulVec_smul, Matrix.mulVec_cramer,
      smul_smul, inv_mul_cancel₀ h, one_smul]
  by_cases e : i = j <;> simp [Matrix.one_apply, Pi.single_apply, e, Ne.symm]

def residual (A : Frame m n) (w : Vec m) (b : Vec n) := b - A.transpose.mulVec w

def project (A : Frame m n) (w : Vec m) (b : Vec n) :=
  w + (liftMatrix A).mulVec (residual A w b)

theorem satisfies (A : Frame m n) (w : Vec m) (b : Vec n) (h : (gram A).det ≠ 0) :
    A.transpose.mulVec (project A w b) = b := by
  rw [project, Matrix.mulVec_add, Matrix.mulVec_mulVec, right_inverse A h, Matrix.one_mulVec]
  simp [residual]

theorem fixes (A : Frame m n) (w : Vec m) (b : Vec n) (h : A.transpose.mulVec w = b) :
    project A w b = w := by simp [project,residual,h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem gram_analytic (A : E → Frame m n) {x : E}
    (h : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) (i j : Fin n) :
    AnalyticAt ℝ (fun y => gram (A y) i j) x :=
  Finset.analyticAt_sum Finset.univ (fun k _ => (h k i).mul (h k j))

theorem lift_analytic (A : E → Frame m n) {x : E}
    (h : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hd : (gram (A x)).det ≠ 0) (k : Fin m) (j : Fin n) :
    AnalyticAt ℝ (fun y => liftMatrix (A y) k j) x := by
  have hs := CKNormalForm.analytic_solve (fun y => gram (A y)) (fun _ => Pi.single j 1)
    (gram_analytic A h) (fun _ => analyticAt_const) hd
  exact Finset.analyticAt_sum Finset.univ (fun i _ => (h k i).mul ((analyticAt_pi_iff.mp hs) i))

theorem project_analytic (A : E → Frame m n) (w : E → Vec m) (b : E → Vec n) {x : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hw : AnalyticAt ℝ w x) (hb : AnalyticAt ℝ b x) (hd : (gram (A x)).det ≠ 0) :
    AnalyticAt ℝ (fun y => project (A y) (w y) (b y)) x := by
  have hr (j : Fin n) : AnalyticAt ℝ (fun y => residual (A y) (w y) (b y) j) x :=
    (analyticAt_pi_iff.mp hb j).sub (Finset.analyticAt_sum Finset.univ
      (fun k _ => (hA k j).mul (analyticAt_pi_iff.mp hw k)))
  exact analyticAt_pi_iff.mpr (fun i => (analyticAt_pi_iff.mp hw i).add
    (Finset.analyticAt_sum Finset.univ (fun j _ => (lift_analytic A hA hd i j).mul (hr j))))

/-- A zero value and zero first derivative of the compatibility error suffice
to preserve the entire prescribed first jet of the trial velocity. -/
theorem project_first_jet (A : E → Frame m n) (w : E → Vec m) (b : E → Vec n) {x : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) (hd : (gram (A x)).det ≠ 0)
    (hz : (A x).transpose.mulVec (w x) = b x)
    (hr : ∀ j, HasFDerivAt (fun y => residual (A y) (w y) (b y) j) (0 : E →L[ℝ] ℝ) x)
    (i : Fin m) (L : E →L[ℝ] ℝ) (hw : HasFDerivAt (fun y => w y i) L x) :
    HasFDerivAt (fun y => project (A y) (w y) (b y) i) L x := by
  have hz' (j : Fin n) : residual (A x) (w x) (b x) j = 0 := by simp [residual,hz]
  have term (j : Fin n) :
      HasFDerivAt (fun y => liftMatrix (A y) i j * residual (A y) (w y) (b y) j) (0 : E →L[ℝ] ℝ) x := by
    simpa [hz'] using
      ((lift_analytic A hA hd i j).differentiableAt.hasFDerivAt.mul (hr j))
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun j _ => term j)
  simpa [project,Matrix.mulVec,dotProduct] using hw.add hs

end
end Conformal49.LongGram
