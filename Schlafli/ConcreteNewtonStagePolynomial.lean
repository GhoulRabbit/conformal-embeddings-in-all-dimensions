import Schlafli.ConcreteNewtonStageJets

namespace Schlafli.ConcreteNewtonStage
open ThreePolynomialSeed ThreeParameterMap NewtonPhysicalBounds NewtonTorusSmoothing
noncomputable section

namespace JetGrowth
variable {I : Type*} {T : I → ℝ} {D : Set P} {a b : ℕ}

theorem constant (ht : ∀ i, 1 ≤ T i) (c : ℝ) : JetGrowth T D 0 (fun _ _ => c) := by
  refine ⟨fun _ _ => contDiff_const,fun j => ⟨|c|,abs_nonneg _,fun i x _ => ?_⟩⟩
  have hp : 1 ≤ (T i)^(j+0) := one_le_pow₀ (ht i)
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  | succ n =>
    rw [iteratedFDeriv_const_of_ne (by omega : n+1 ≠ 0)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (abs_nonneg _) (zero_le_one.trans hp)

theorem scale {f : I → P → ℝ} (h : JetGrowth T D a f) (c : ℝ) :
    JetGrowth T D a (fun i x => c*f i x) :=
  h.applyLinear (c • ContinuousLinearMap.id ℝ ℝ)

theorem coordDerivative {m : ℕ} {f : I → P → Fin m → ℝ}
    (h : ∀ k, JetGrowth T D a (fun i x => f i x k)) (p : P) (k : Fin m) :
    JetGrowth T D (a+1) (fun i x => fderiv ℝ (f i) x p k) := by
  have hd := (h k).deriv.applyLinear (ContinuousLinearMap.apply ℝ ℝ p)
  have eq : (fun i x => fderiv ℝ (f i) x p k) =
      (fun i x => (ContinuousLinearMap.apply ℝ ℝ p) (fderiv ℝ (fun y => f i y k) x)) := by
    funext i x
    rw [show fderiv ℝ (f i) x = ContinuousLinearMap.pi
        (fun l => fderiv ℝ (fun y => f i y l) x) from
      fderiv_pi fun l => ((h l).smooth i 1).differentiable (by norm_num) x]
    rfl
  rw [eq]
  exact hd

theorem dot3 {u v : I → P → P} (ht : ∀ i, 1 ≤ T i)
    (hu : ∀ k, JetGrowth T D a (fun i x => u i x k))
    (hv : ∀ k, JetGrowth T D b (fun i x => v i x k)) :
    JetGrowth T D (a+b) (fun i x => dot (u i x) (v i x)) :=
  (((hu 0).mul (hv 0) ht).add ((hu 1).mul (hv 1) ht)).add ((hu 2).mul (hv 2) ht)

/-- The actual reduced metric is only cubic in the value and first jets.
Leibniz distributes j derivatives among its factors, so a fixed power
11 suffices at *every* order. No high-order product estimate is assumed. -/
theorem reducedGrowth (ht : ∀ i, 1 ≤ T i) (s : ℝ) (z : I → State)
    (hu : ∀ k, JetGrowth T D 3 (fun i x => (z i).1 x k))
    (hv : ∀ k, JetGrowth T D 3 (fun i x => (z i).2.1 x k))
    (hw : JetGrowth T D 3 (fun i x => (z i).2.2 x)) (p q : P) :
    JetGrowth T D 11 (fun i x => reducedMap s (z i).1 (z i).2.1 (z i).2.2 x p q) := by
  let u := fun (p : P) i x => fderiv ℝ (z i).1 x p
  let v := fun (p : P) i x => fderiv ℝ (z i).2.1 x p
  have U (p : P) (l : Fin 3) : JetGrowth T D 4 (fun i x => u p i x l) :=
    coordDerivative hu p l
  have V (p : P) (l : Fin 2) : JetGrowth T D 4 (fun i x => v p i x l) :=
    coordDerivative hv p l
  have dotRight : JetGrowth T D 4 (fun i x => dot (u p i x) q) :=
    dot3 (v:=fun _ _ => q) ht (U p) (fun l => constant ht (q l))
  have dotLeft : JetGrowth T D 4 (fun i x => dot p (u q i x)) :=
    dot3 (u:=fun _ _ => p) ht (fun l => constant ht (p l)) (U q)
  have center := (((((dotRight.add dotLeft).weaken ht (by decide : 4 ≤ 8)).add
    ((V p 0).mul (V q 0) ht)).add ((V p 1).mul (V q 1) ht)).add
    ((dot3 ht (U p) (U q)).scale s))
  have factor := ((constant ht 1).weaken ht (by decide : 0 ≤ 3)).add (hw.scale s)
  have low : JetGrowth T D 3 (fun i x => (z i).2.2 x * dot p q) :=
    hw.mul (constant ht (dot p q)) ht
  exact (low.weaken ht (by decide : 3 ≤ 11)).add (factor.mul center ht)

/-- Form the actual metric residual against any fixed tangent pair. The
target h is a smooth representative of the rescaled metric on the fixed ball. -/
theorem actualResidualGrowth (ht : ∀ i, 1 ≤ T i) {K : Set P} (hk : IsCompact K) (hD : D ⊆ K)
    (h : P → ℝ) (hh : ∀ k : ℕ, ContDiff ℝ k h) (s : ℝ) (z : I → State)
    (hu : ∀ k, JetGrowth T D 3 (fun i x => (z i).1 x k))
    (hv : ∀ k, JetGrowth T D 3 (fun i x => (z i).2.1 x k))
    (hw : JetGrowth T D 3 (fun i x => (z i).2.2 x)) (p q : P) :
    JetGrowth T D 11 (fun i x => h x-reducedMap s (z i).1 (z i).2.1 (z i).2.2 x p q) := by
  have geom := (reducedGrowth ht s z hu hv hw p q).scale (-1)
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (((fixed ht K hk hD h hh).weaken ht (by decide : 0 ≤ 11)).add geom)

end JetGrowth
#print axioms JetGrowth.actualResidualGrowth
end
end Schlafli.ConcreteNewtonStage

