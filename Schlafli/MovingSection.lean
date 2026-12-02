import Schlafli.MovingEvolution

namespace Schlafli.MovingSection
open Matrix ThreeMovingPencil ThreeMovingGeometry ThreePolynomialEnergy MovingEvolution
noncomputable section

def unitDir (i : I) : P := (1:J3) i
private def proj3 (i : I) : P →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- Order of the transformed coordinates: time, y₁, y₂. -/
def coords : P →L[ℝ] P := ContinuousLinearMap.pi
  ![proj3 0 + proj3 1 + proj3 2, proj3 0 - proj3 2, proj3 1 - proj3 2]

theorem coords_dir (i : I) :
    coords (unitDir i) = unitDir 0 + (firstCov i) • unitDir 1 + (secondCov i) • unitDir 2 := by
  ext j; fin_cases i <;> fin_cases j <;>
    norm_num [coords,proj3,unitDir,firstCov,secondCov,Matrix.one_apply,Fin.isValue,I] <;> norm_num [Fin.ext_iff]

def jac (f : P → P) (x : P) : J3 := fun i => fderiv ℝ f x (unitDir i)

/-- Equality of actual derivatives for every differentiable solution of the
transformed Cauchy equation under the fixed, nonorthogonal coordinate change. -/
theorem pullback_jet (f : P → P) (x : P) (hf : DifferentiableAt ℝ f (coords x)) :
    jac (f ∘ coords) x = physicalJet (jac f (coords x) 0) (jac f (coords x) 1)
      (jac f (coords x) 2) := by
  ext i j
  change (fderiv ℝ (f ∘ coords) x (unitDir i)) j = _
  rw [fderiv_comp x hf coords.differentiableAt, coords.fderiv,ContinuousLinearMap.comp_apply, coords_dir]
  simp [physicalJet,outer,jac]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {n : WithTop ℕ∞}

/-- Every component of the actual recovered section is smooth on the
same determinant chart. The argument applies to arbitrary smooth order. -/
theorem recover_on (z : E → Jet) (X : E → P) (J H : E → J3)
    (hz₀ : ContDiffOn ℝ n (fun x => (z x).1) Ω)
    (hz₁ : ∀ (a : Fin 2) (p q : I), ContDiffOn ℝ n (fun x => (z x).2.1 a p q) Ω)
    (hz₂ : ∀ (a : Fin 2) (p q k : I), ContDiffOn ℝ n (fun x => (z x).2.2 a p q k) Ω)
    (hx : ∀ p, ContDiffOn ℝ n (fun x => X x p) Ω)
    (hj : ∀ p, ContDiffOn ℝ n (fun x => J x p p) Ω)
    (hh : ∀ p, ContDiffOn ℝ n (fun x => H x p p) Ω)
    (det : ∀ x ∈ Ω, 2 < (pivot (z x)).det) (q : Six) :
    ContDiffOn ℝ n (fun x => recover (z x) (X x) (J x) (H x) q) Ω := by
  have hp (i k : Six) : ContDiffOn ℝ n (fun x => pivot (z x) i k) Ω := by
    rcases i with i|i <;> rcases k with k|k
    · exact contDiffOn_const.add (hz₀.mul (hz₁ 0 i k))
    · change ContDiffOn ℝ n (fun x => if k.val=2 then (0:ℝ) else (z x).2.1 1 i k) Ω
      split <;> first | exact contDiffOn_const | exact hz₁ _ _ _
    · exact hz₀.mul (hz₂ 0 i i k)
    · change ContDiffOn ℝ n (fun x => if k.val=2 then met (z x) i i else (z x).2.2 1 i i k) Ω
      split
      · have sm : ContDiffOn ℝ n (fun x => ∑ j, (z x).2.1 0 i j * (z x).2.1 0 i j) Ω :=
          ContDiffOn.sum fun j _ => (hz₁ 0 i j).mul (hz₁ 0 i j)
        exact contDiffOn_const.add (hz₀.mul (((((hz₁ 0 i i).add (hz₁ 0 i i)).add
          ((hz₁ 1 i 0).mul (hz₁ 1 i 0))).add ((hz₁ 1 i 1).mul (hz₁ 1 i 1))).add (hz₀.mul sm)))
      · exact hz₂ _ _ _ _
  have inv (i j : Six) : ContDiffOn ℝ n (fun x => safeInv (pivot (z x)) i j) Ω := by
    apply (PivotRegularity.inverse_entry_on (fun x => pivot (z x)) hp
      (fun x h => by linarith [det x h]) i j).congr
    intro x h; rw [safe_eq _ (by linarith [det x h])]
  have rhs (i : Six) : ContDiffOn ℝ n (fun x => inputs (X x) (J x) (H x) i) Ω := by
    cases i with
    | inl i => exact hx i
    | inr i => exact (hj i).sub (hh i)
  unfold recover Matrix.mulVec dotProduct
  apply ContDiffOn.sum
  exact fun j _ => (inv q j).mul (rhs j)

/-- A normalized Cauchy solution gives both physical row identities for the
single smooth reconstruction. This uses its actual spatial derivatives. -/
theorem physical_rows (z : Jet) (f : P → P) (x : P) (H : J3)
    (hf : DifferentiableAt ℝ f (coords x))
    (hp : 2 < (pivot z).det) (ht : 4 < (time z).det)
    (ev : jac f (coords x) 0 = normalized z (1,0) *ᵥ jac f (coords x) 1 +
      normalized z (0,1) *ᵥ jac f (coords x) 2 + safeInv (time z) *ᵥ force z (f (coords x)) H) :
    let X := f (coords x)
    let J := jac (f ∘ coords) x
    let b := recover z X J H
    pivot z *ᵥ b = inputs X J H ∧ remaining z *ᵥ b = (1/2:ℝ) • off3 J - normalOff H := by
  dsimp only
  rw [pullback_jet f x hf]
  exact all_rows_of_evolution _ _ _ _ _ _ hp ht ev

#print axioms physical_rows
#print axioms recover_on
end
end Schlafli.MovingSection


