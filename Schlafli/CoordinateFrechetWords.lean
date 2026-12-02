import Schlafli.CoordinateMultilinearNorm
import Schlafli.DirectionalJetWords

namespace Schlafli.CoordinateFrechetWords
open Set Filter SpatialJetSmooth DirectionalJetWords
open scoped Topology ContDiff BigOperators
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def evaluation {n : ℕ} (v : Fin n → E) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) →L[ℝ] F :=
  LinearMap.mkContinuous { toFun := fun L => L v
                           map_add' := fun _ _ => rfl
                           map_smul' := fun _ _ => rfl } (∏ j, ‖v j‖)
    (fun L => (L.le_opNorm v).trans_eq (mul_comm _ _))

/-- Ordinary C-infinity regularity on the actual open chart suffices for
identification of directional words and coordinate entries. -/
theorem entries {O : Set E} (op : IsOpen O) {f : E → F} (hf : ContDiffOn ℝ ∞ f O) :
    ∀ n (v : Fin n → E) x, x ∈ O →
      word (List.ofFn v) f x = iteratedFDeriv ℝ n f x v := by
  intro n
  induction n with
  | zero =>
    intro v x _
    simp [List.ofFn_zero,iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro v x hx
    rw [List.ofFn_succ,word_cons,dir,iteratedFDeriv_succ_apply_left]
    let tail := Fin.tail v
    have eq : word (List.ofFn tail) f =ᶠ[𝓝 x] (evaluation tail) ∘ iteratedFDeriv ℝ n f := by
      filter_upwards [op.mem_nhds hx] with y hy
      exact ih tail y hy
    change fderiv ℝ (word (List.ofFn tail) f) x (v 0) = _
    rw [eq.fderiv_eq]
    have hwithin := (hf.differentiableOn_iteratedFDerivWithin (m:=n)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) op.uniqueDiffOn x hx).differentiableAt (op.mem_nhds hx)
    have reg : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      hwithin.congr_of_eventuallyEq (by filter_upwards [op.mem_nhds hx] with y hy; exact (iteratedFDerivWithin_of_isOpen n op hy).symm)
    rw [((evaluation (F:=F) tail).hasFDerivAt.comp x reg.hasFDerivAt).fderiv]
    rfl

theorem op_bound {O : Set SpatialJetSmooth.P} (op : IsOpen O) {f : SpatialJetSmooth.P → F}
    (hf : ContDiffOn ℝ ∞ f O) (n : ℕ) (x : SpatialJetSmooth.P) (hx : x ∈ O) (C : ℝ)
    (h : ∀ s : List (Fin 3), s.length = n →
       ‖word (List.replicate (s.count 0) (DirectionalJetWords.axis 0))
         (word ((spatial s).map (DirectionalJetWords.axis ∘ Fin.succ)) f) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (3:ℝ)^n * C := by
  apply CoordinateMultilinearNorm.uniform_bound
  intro w
  let s := List.ofFn w
  have align : (s.map DirectionalJetWords.axis) = List.ofFn (fun i => CoordinateMultilinearNorm.axis (w i)) := by
    rw [List.map_ofFn]; rfl
  have z := time_first op hf s hx
  have a := entries op hf n (fun i => CoordinateMultilinearNorm.axis (w i)) x hx
  rw [← a,← align,z]
  exact h s List.length_ofFn

#print axioms entries
#print axioms op_bound
end
end Schlafli.CoordinateFrechetWords
