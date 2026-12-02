import Schlafli.SeeleyPiMeasure
import Schlafli.SeeleySmoothCube

namespace Schlafli.SeeleyCube
open MeasureTheory SeeleyInterval SeeleyParameters Function
open scoped ENNReal Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {i : Fin 3} {f : P → E}

theorem Pure.onFiber (a : Pure i f) (k : ℕ) (y : Fin 2 → ℝ) :
    iteratedDeriv k (fun t : ℝ => f (i.insertNth t y)) = fun t => a.v k (i.insertNth t y) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero,a.zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]; funext t
    simpa only [Fin.update_insertNth] using (a.d k (i.insertNth 0 y) t).deriv

theorem Pure.smoothFiber (a : Pure i f) (y : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => f (i.insertNth t y)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _; rw [a.onFiber]
  intro t; exact (by simpa only [Fin.update_insertNth] using (a.d k (i.insertNth 0 y) t).differentiableAt)

theorem Pure.massFiber (a : Pure i f) (s : Finset (Fin 3)) (k : ℕ) :
    massBox s (a.v k) = pureEnergy (other s i) (marginal s i) (fun y t => f (i.insertNth t y)) k := by
  rw [massBox,sliceMeasure _ i _ ((a.cont k).enorm.measurable.pow_const 2)]
  unfold pureEnergy
  simp only [a.onFiber,insertPoint]

theorem Pure.measFiber (a : Pure i f) (k : ℕ) :
    Measurable (fun p : (Fin 2 → ℝ) × ℝ => ‖iteratedDeriv k (fun t => f (i.insertNth t p.1)) p.2‖ₑ^2) := by
  simp only [a.onFiber]
  exact ((a.cont k).enorm.measurable.pow_const 2).comp (insertMeasurable i)

theorem Pure.agrees {g : P → E} (a : Pure i f) (b : Pure i g) (h : f=g) (k : ℕ) :
    a.v k = b.v k := by
  subst g; funext x
  have q := congrFun ((a.onFiber k (i.removeNth x)).symm.trans (b.onFiber k (i.removeNth x))) (x i)
  simpa only [Fin.insertNth_self_removeNth] using q

theorem fiberAxis (f : P → E) (i : Fin 3) (y : Fin 2 → ℝ) :
    (fun t => axis i f (i.insertNth t y)) = interval (fun t => f (i.insertNth t y)) := by
  funext t; simp only [axis,Fin.update_insertNth,Fin.insertNth_apply_same]

theorem normalBound (k : ℕ) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {i : Fin 3} {f : P → E} (a : Pure i f)
    (s : Finset (Fin 3)), i ∉ s → massBox (insert i s) (a.normal.v k) ≤
      C*∑ l ∈ Finset.range (k+1), massBox s (a.v l) := by
  obtain ⟨C,hC,bd⟩ := productDerivativeBound (E:=E) k
  refine ⟨C,hC,?_⟩; intro i f a s hi
  have hm := a.normal.measFiber k
  simp only [fiberAxis] at hm
  have b := bd (other s i) (fun y t => f (i.insertNth t y)) a.smoothFiber a.measFiber hm
  have eq : (fun y t => axis i f (i.insertNth t y)) = (fun y => interval (fun t => f (i.insertNth t y))) :=
    funext (fiberAxis f i)
  simp only [Pure.massFiber,other_insert,eq,marginal,hi,Finset.mem_insert_self,if_false,if_true]
  exact b

def grade {i : Fin 3} {f : P → E} (s : Finset (Fin 3)) (a : Pure i f) (k : ℕ) :=
  ∑ l ∈ Finset.range (k+1), massBox s (a.v l)

theorem extendGrade (k : ℕ) : ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ {j : Fin 3} {f : P → E} (a : Pure j f)
    (s : Finset (Fin 3)) (i : Fin 3), i ∉ s → grade (insert i s) (a.extend i) k ≤ D * grade s a k := by
  choose d hd bd using fun l => normalBound (E:=E) l
  let s0 := Finset.range (k+1)
  let C := (2*(1+ENNReal.ofReal (SeeleyExtension.C 0)))^2
  have hC : C < ⊤ := ENNReal.pow_lt_top (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.ofReal_lt_top⟩))
  let N := ∑ l ∈ s0, d l
  have hN : N<⊤ := ENNReal.sum_lt_top.mpr fun l _ => hd l
  refine ⟨max C N,max_lt hC hN,?_⟩
  intro j f a s i hi
  by_cases h : j = i
  · subst i
    simp only [Pure.extend,dif_pos rfl]
    refine le_trans ?_ (mul_le_mul_right' (le_max_right C N) _)
    unfold N grade
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro l hl
    refine (bd l a s hi).trans (mul_le_mul_left' ?_ _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by have := Finset.mem_range.mp hl; omega))
      (fun _ _ _ => zero_le _)
  · simp only [Pure.extend,dif_neg h]
    refine le_trans ?_ (mul_le_mul_right' (le_max_left C N) _)
    unfold grade; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro l _
    obtain ⟨A,b⟩ := a.bounded l
    exact axis_zero_bound s i hi _ (a.cont l) b

/-- No-loss true three-dimensional Sobolev estimate, on precisely the
initial cube. Every integral uses the corresponding product Lebesgue
measure on all three axes; all three extension stages are executed. -/
theorem tensorGrade (k : ℕ) : ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ {j : Fin 3} {f : P → E} (a : Pure j f),
    grade Finset.univ (a.tensor) k ≤ C * grade ∅ a k := by
  obtain ⟨D,hD,bd⟩ := extendGrade (E:=E) k
  refine ⟨D^3,ENNReal.pow_lt_top hD,?_⟩; intro j f a
  have b0 := bd a ∅ 2 (by decide)
  have b1 := bd (a.extend 2) {2} 1 (by decide)
  have b2 := bd ((a.extend 2).extend 1) {1,2} 0 (by decide)
  have idx : insert (0:Fin 3) ({1,2}:Finset (Fin 3)) = Finset.univ := by decide
  rw [idx] at b2
  have eq : grade Finset.univ a.tensor k = grade Finset.univ (((a.extend 2).extend 1).extend 0) k := by
    apply Finset.sum_congr rfl; intro l _
    exact congrArg (massBox Finset.univ) (Pure.agrees a.tensor _ (axes_cube f).symm l)
  rw [eq]
  refine b2.trans ((mul_le_mul_left' b1 D).trans ((mul_le_mul_left' (mul_le_mul_left' b0 D) D).trans_eq ?_))
  ring

#print axioms tensorGrade
end
end Schlafli.SeeleyCube
