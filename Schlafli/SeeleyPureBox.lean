import Schlafli.SeeleyNormalJets
import Schlafli.SeeleyCube

namespace Schlafli.SeeleyCube
open SeeleyNormalJets SeeleyParameters SeeleyInterval Function
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def axis (i : Fin 3) (f : P → E) (x : P) : E :=
  interval (fun t => f (update x i t)) (x i)

structure Pure (i : Fin 3) (f : P → E) where
  v : ℕ → P → E
  zero : v 0 = f
  cont : ∀ k, Continuous (v k)
  bounded : ∀ k, ∃ A : ℝ, ∀ x, ‖v k x‖ ≤ A
  d : ∀ k x t, HasDerivAt (fun s => v k (update x i s)) (v (k+1) (update x i t)) t

variable {f : P → E} {i j : Fin 3}

def Pure.slice (a : Pure i f) : Jet P E where
  v k x y := a.v k (update x i y)
  cont k := (a.cont k).comp (continuous_update i)
  bounded k := by obtain ⟨A,b⟩ := a.bounded k; exact ⟨A,fun x y => b _⟩
  deriv := a.d

def Pure.normal (a : Pure i f) : Pure i (axis i f) where
  v k x := a.slice.full.v k (update x i 0) (x i)
  zero := by
    funext x; rw [Jet.full_zero]
    change interval (fun t => a.v 0 (update (update x i 0) i t)) (x i) = axis i f x
    simp only [update_idem,a.zero,axis]
  cont k := (a.slice.full.cont k).comp ((continuous_id.update i continuous_const).prodMk (continuous_apply i))
  bounded k := by obtain ⟨A,b⟩ := a.slice.full.bounded k; exact ⟨A,fun x => b _ _⟩
  d k x t := by
    simp only [update_self,update_idem]
    exact a.slice.full.deriv k (update x i 0) t

def Pure.transverse (a : Pure j f) (ne : j ≠ i) : Pure j (axis i f) where
  v k := axis i (a.v k)
  zero := by rw [a.zero]
  cont k := by
    obtain ⟨A,b⟩ := a.bounded k
    exact continuousInterval _ _ ((a.cont k).comp (continuous_update i)) (continuous_apply i) (fun x y => b _)
  bounded k := by
    obtain ⟨A,b⟩ := a.bounded k
    exact ⟨upper A,fun x => boundedInterval _ A (fun _ => b _) _⟩
  d k x t := by
    obtain ⟨A,b⟩ := a.bounded k
    obtain ⟨B,c⟩ := a.bounded (k+1)
    simp only [axis,update_of_ne ne.symm,update_comm ne]
    exact parameterDerivative (fun s y => a.v k (update (update x i y) j s))
      (fun s y => a.v (k+1) (update (update x i y) j s)) (fun s y => a.d k _ s)
      (fun s y => b _) (fun s y => c _) t (x i)

def Pure.extend (a : Pure j f) (i : Fin 3) : Pure j (axis i f) := by
  by_cases eq : j=i
  · subst i; exact a.normal
  · exact a.transverse eq

theorem axes_cube (f : P → E) : axis 0 (axis 1 (axis 2 f)) = cube f := by
  funext x
  unfold axis cube
  simp only [update_of_ne (by decide : (1:Fin 3) ≠ 0),update_of_ne (by decide : (2:Fin 3) ≠ 1),
    update_of_ne (by decide : (2:Fin 3) ≠ 0)]
  congr 1; funext a; congr 1; funext b; congr 1; funext c; apply congrArg f
  funext i; fin_cases i <;> simp [update_self,update_of_ne]

/-- All three pure derivative towers of the tensor extension are jointly
continuous and remain uniformly bounded at every finite order. -/
def Pure.tensor (a : Pure j f) : Pure j (cube f) := by
  rw [← axes_cube]
  exact ((a.extend 2).extend 1).extend 0

#print axioms Pure.tensor
end
end Schlafli.SeeleyCube
