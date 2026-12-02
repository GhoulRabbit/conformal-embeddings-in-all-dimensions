import Schlafli.SeeleyPureBox
import Mathlib.Analysis.Calculus.Deriv.Pi

namespace Schlafli.SeeleyCube
open SeeleyInterval Function Set
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def dir (i : Fin 3) (f : P → E) : P → E := fun x => fderiv ℝ f x (Pi.single i 1)
def dirs (i : Fin 3) (f : P → E) : ℕ → P → E
  | 0 => f
  | n+1 => dir i (dirs i f n)

theorem dirs_smooth (i : Fin 3) (f : P → E) (h : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (dirs i f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem smoothPure (f : P → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin 3) :
    Nonempty (Pure i f) := by
  refine ⟨⟨dirs i f,rfl,fun k => (dirs_smooth i f hf k).continuous,?_,?_⟩⟩
  · intro k
    have comp : HasCompactSupport (dirs i f k) := by
      induction k with
      | zero => exact hc
      | succ k ih => exact ih.fderiv_apply ℝ (Pi.single i 1)
    obtain ⟨M,b⟩ := comp.exists_bound_of_continuousOn (dirs_smooth i f hf k).continuous.continuousOn
    refine ⟨max 0 M,fun x => ?_⟩
    by_cases hx : x ∈ tsupport (dirs i f k)
    · exact (b x hx).trans (le_max_right _ _)
    · have z : dirs i f k x=0 := by
        by_contra hn
        exact hx (subset_closure hn)
      rw [z,norm_zero]; exact le_max_left _ _
  · intro k x t
    exact ((dirs_smooth i f hf k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_update x i t)

def hood (t : ℝ) := Real.smoothTransition (t+2)*Real.smoothTransition (3-t)
def localizer (x : P) := ∏ i : Fin 3, hood (x i)

theorem hood_smooth : ContDiff ℝ ∞ hood :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem localizer_smooth : ContDiff ℝ ∞ localizer := by
  have eq : localizer = fun x : P => hood (x 0)*hood (x 1)*hood (x 2) := by
    funext x; unfold localizer; rw [Fin.prod_univ_three]
  rw [eq]
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun x : P => hood (x i)) :=
    hood_smooth.comp ((ContinuousLinearMap.proj i : P →L[ℝ] ℝ).contDiff)
  exact ((h 0).mul (h 1)).mul (h 2)

theorem localizer_compact : HasCompactSupport localizer := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=fun _ : Fin 3 => (-2:ℝ)) (b:=fun _ => (3:ℝ)))
  intro x hx; by_contra hn
  have h : ∃ i : Fin 3, x i < -2 ∨ 3 < x i := by
    by_contra! h
    exact hn ⟨fun i => (h i).1,fun i => (h i).2⟩
  obtain ⟨i,hi⟩ := h
  apply hx; apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with hi|hi
  · simp [hood,Real.smoothTransition.zero_of_nonpos (show x i+2 ≤ 0 by linarith)]
  · simp [hood,Real.smoothTransition.zero_of_nonpos (show 3-x i ≤ 0 by linarith)]

theorem localizer_one {x : P} (hx : x ∈ unitCube) : localizer x = 1 := by
  apply Finset.prod_eq_one; intro i _
  have a := (hx i).1; have b := (hx i).2
  simp [hood,Real.smoothTransition.one_of_one_le (show 1 ≤ x i+2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 3-x i by linarith)]

/-- The actual tensor extension of every ambient smooth input has a
continuous bounded pure jet tower in each physical coordinate. -/
theorem smoothTensorPure (f : P → E) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Nonempty (Pure i (cube f)) := by
  let g := fun x => localizer x • f x
  have h : cube g = cube f := cube_dependsOnly (fun x hx => by simp [g,localizer_one hx])
  rw [← h]
  obtain ⟨t⟩ := smoothPure g (localizer_smooth.smul hf) localizer_compact.smul_right i
  exact ⟨t.tensor⟩

#print axioms smoothTensorPure
end
end Schlafli.SeeleyCube
