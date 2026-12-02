import Schlafli.PhysicalRightInverse

namespace Schlafli.RealCauchyRightInverse
open Set Matrix ThreeMovingPencil MovingEvolution ParameterVariation MovingMetricIdentity CauchyToMetric
noncomputable section
set_option maxHeartbeats 1500000

abbrev Z := Fin 3 → ℂ
abbrev SpaceTime := ℝ × (ℝ × ℝ)

def spacetime : T →L[ℝ] SpaceTime :=
  (ContinuousLinearMap.proj (R:=ℝ) 0).prod
    ((ContinuousLinearMap.proj (R:=ℝ) 1).prod (ContinuousLinearMap.proj (R:=ℝ) 2))

def reVec : Z →L[ℝ] T := ContinuousLinearMap.pi fun i =>
  Complex.reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) i)

def realSolution (U : SpaceTime → Z) : T → T := reVec ∘ U ∘ spacetime

def dt (U : SpaceTime → Z) (q : SpaceTime) := deriv (fun r => U (r,q.2)) q.1
def dy (U : SpaceTime → Z) (q : SpaceTime) := deriv (fun r => U (q.1,r,q.2.2)) q.2.1
def dz (U : SpaceTime → Z) (q : SpaceTime) := deriv (fun r => U (q.1,q.2.1,r)) q.2.2

def act (A : J3) (v : Z) : Z := fun i => ∑ j, (A i j : ℂ)*v j
def embed (v : T) : Z := fun i => (v i : ℂ)

theorem real_act (A : J3) (v : Z) : reVec (act A v) = A *ᵥ reVec v := by
  ext i
  simp [reVec,act,Matrix.mulVec,dotProduct,Complex.mul_re]

theorem real_embed (v : T) : reVec (embed v) = v := by ext i; rfl

/-- The actual lower-order coefficient multiplying the unknown and the actual source
coming from the prescribed symmetric metric error. -/
def zeroth (z : Jet) : J3 :=
  safeInv (ThreeMovingPencil.time z) * ((2:ℝ) • (mix z).submatrix id Sum.inl)

def source (z : Jet) (H : J3) : T :=
  safeInv (ThreeMovingPencil.time z) *ᵥ MovingEvolution.force z 0 H

theorem lower_source (z : Jet) (X : T) (H : J3) :
    zeroth z *ᵥ X + source z H = safeInv (ThreeMovingPencil.time z) *ᵥ MovingEvolution.force z X H := by
  have split (i : I) : (mix z *ᵥ stack X (-diag3 H)) i =
      ((mix z).submatrix id Sum.inl *ᵥ X) i + (mix z *ᵥ stack 0 (-diag3 H)) i := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,stack,Matrix.submatrix_apply]
  unfold zeroth source MovingEvolution.force
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_add]
  apply congrArg (fun p : T => safeInv (ThreeMovingPencil.time z) *ᵥ p)
  ext i
  rw [Matrix.smul_mulVec_assoc]
  change 2 * ((mix z).submatrix id Sum.inl *ᵥ X) i +
    2 * (normalOff H i + (mix z *ᵥ stack 0 (-diag3 H)) i) =
    2 * (normalOff H i + (mix z *ᵥ stack X (-diag3 H)) i)
  rw [split]; ring

private theorem jac_coord {U : SpaceTime → Z} {y : T} (hu : DifferentiableAt ℝ U (spacetime y))
    (j : I) :
    MovingSection.jac (realSolution U) y j = reVec (fderiv ℝ U (spacetime y) (spacetime (MovingSection.unitDir j))) := by
  unfold MovingSection.jac realSolution
  rw [fderiv_comp _ reVec.differentiableAt (hu.comp _ spacetime.differentiableAt),
    fderiv_comp _ hu spacetime.differentiableAt, reVec.fderiv, spacetime.fderiv]
  rfl

theorem chart_derivatives {U : SpaceTime → Z} {y : T} (hu : DifferentiableAt ℝ U (spacetime y)) :
    MovingSection.jac (realSolution U) y 0 = reVec (dt U (spacetime y)) ∧
    MovingSection.jac (realSolution U) y 1 = reVec (dy U (spacetime y)) ∧
    MovingSection.jac (realSolution U) y 2 = reVec (dz U (spacetime y)) := by
  let q := spacetime y
  have dp₀ : HasDerivAt (fun r : ℝ => (r,q.2)) ((1:ℝ),(0,0)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
  have dp₁ : HasDerivAt (fun r : ℝ => (q.1,r,q.2.2)) ((0:ℝ),(1,0)) q.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have dp₂ : HasDerivAt (fun r : ℝ => (q.1,q.2.1,r)) ((0:ℝ),(0,1)) q.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have e₀ := (hu.hasFDerivAt.comp_hasDerivAt q.1 dp₀).deriv
  have e₁ := (hu.hasFDerivAt.comp_hasDerivAt q.2.1 dp₁).deriv
  have e₂ := (hu.hasFDerivAt.comp_hasDerivAt q.2.2 dp₂).deriv
  have h₀ : spacetime (MovingSection.unitDir 0) = (1,0,0) := by
    norm_num [spacetime,MovingSection.unitDir,Matrix.one_apply] <;> decide
  have h₁ : spacetime (MovingSection.unitDir 1) = (0,1,0) := by
    norm_num [spacetime,MovingSection.unitDir,Matrix.one_apply] <;> decide
  have h₂ : spacetime (MovingSection.unitDir 2) = (0,0,1) := by
    norm_num [spacetime,MovingSection.unitDir,Matrix.one_apply] <;> decide
  simp only [jac_coord hu,h₀,h₁,h₂]
  exact ⟨congrArg reVec e₀.symm,congrArg reVec e₁.symm,congrArg reVec e₂.symm⟩

def observation (x : T) := spacetime (MovingSection.coords x)

def Evolves (U : SpaceTime → Z) (z : Jet) (H : J3) (q : SpaceTime) : Prop :=
  dt U q = act (normalized z (1,0)) (dy U q) + act (normalized z (0,1)) (dz U q) +
    act (zeroth z) (U q) + embed (source z H)

theorem real_evolves {U : SpaceTime → Z} {z : Jet} {H : J3} {y : T}
    (hu : DifferentiableAt ℝ U (spacetime y)) (ev : Evolves U z H (spacetime y)) :
    let Y := MovingSection.jac (realSolution U) y
    Y 0 = normalized z (1,0) *ᵥ Y 1 + normalized z (0,1) *ᵥ Y 2 +
      safeInv (ThreeMovingPencil.time z) *ᵥ MovingEvolution.force z (realSolution U y) H := by
  dsimp only
  obtain ⟨j0,j1,j2⟩ := chart_derivatives hu
  rw [j0,j1,j2]
  have e := congrArg reVec ev
  simp only [map_add,real_act,real_embed] at e
  rw [add_assoc,lower_source] at e
  exact e

/-- Component ordering agrees with the synthesized physical Galerkin equation. -/
def rowRhs (U : SpaceTime → Z) (z : Jet) (H : J3) (q : SpaceTime) (i : I) : ℂ :=
  (∑ j, ((zeroth z i j : ℂ)*U q j +
    ((ThreeMovingPencil.normalized z (1,0) i j : ℂ)*dy U q j +
      (ThreeMovingPencil.normalized z (0,1) i j : ℂ)*dz U q j))) +
      (source z H i : ℂ)

theorem rows_eq (U : SpaceTime → Z) (z : Jet) (H : J3) (q : SpaceTime) :
    rowRhs U z H q = act (normalized z (1,0)) (dy U q) + act (normalized z (0,1)) (dz U q) +
      act (zeroth z) (U q) + embed (source z H) := by
  funext i
  simp only [rowRhs,act,embed,Finset.sum_add_distrib,Pi.add_apply]
  abel

/-- A closed-slab time derivative computes the ordinary time derivative of the jointly
smooth representative even at either endpoint. -/
theorem evolves_slab {U : SpaceTime → Z} {q : SpaceTime} (hu : DifferentiableAt ℝ U q)
    {a b : ℝ} (hab : a < b) (hq : q.1 ∈ Icc a b) (z : Jet) (H : J3)
    (eqn : HasDerivWithinAt (fun r => U (r,q.2)) (rowRhs U z H q) (Icc a b) q.1) :
    Evolves U z H q := by
  have path : HasDerivAt (fun r : ℝ => (r,q.2)) ((1:ℝ),(0,0)) q.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have timeD : DifferentiableAt ℝ (fun r => U (r,q.2)) q.1 :=
    (hu.hasFDerivAt.comp_hasDerivAt q.1 path).differentiableAt
  have uniq := uniqueDiffOn_Icc hab q.1 hq
  have h := (timeD.hasDerivAt.hasDerivWithinAt.derivWithin uniq).symm.trans (eqn.derivWithin uniq)
  exact h.trans (rows_eq U z H q)

/-- Solve the original metric variation on all of the given open domain. Both halves
of the actual closed-slab PDE are used with their endpoint derivatives; in particular
the interface t=0 belongs to the recovered solution. -/
theorem solve_on {s : ℝ} {u : T → T} {v : T → N} {w : T → ℝ} {e : T → J3}
    {D : Set T} {Ω : Set SpaceTime} (op : IsOpen D) (opΩ : IsOpen Ω)
    (maps : MapsTo observation D Ω)
    (hu : ContDiffOn ℝ Inf u D) (hv : ContDiffOn ℝ Inf v D)
    (hw : ContDiffOn ℝ Inf w D) (he : ∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) D)
    (es : ∀ x ∈ D, ∀ i j, e x i j=e x j i)
    (ha : ∀ x ∈ D, 0 < 1+s*w x) (hp : ∀ x ∈ D, 2 < (pivot (actualJet s u v x)).det)
    (ht : ∀ x ∈ D, 4 < (ThreeMovingPencil.time (actualJet s u v x)).det)
    (U : SpaceTime → Z) (hU : ContDiffOn ℝ Inf U Ω)
    {L : ℝ} (hL : 0 < L) (slab : ∀ x ∈ D, (observation x).1 ∈ Icc (-L) L)
    (pos : ∀ x ∈ D, 0 ≤ (observation x).1 → HasDerivWithinAt (fun r => U (r,(observation x).2))
      (rowRhs U (actualJet s u v x) (PhysicalRightInverse.datum s w e x) (observation x))
      (Icc (0:ℝ) L) (observation x).1)
    (neg : ∀ x ∈ D, (observation x).1 ≤ 0 → HasDerivWithinAt (fun r => U (r,(observation x).2))
      (rowRhs U (actualJet s u v x) (PhysicalRightInverse.datum s w e x) (observation x))
      (Icc (-L) 0) (observation x).1) :
    let b := state s u v (realSolution U) (PhysicalRightInverse.datum s w e)
    (∀ i, ContDiffOn ℝ Inf (fun x => b x i) D) ∧ ∀ x ∈ D, ∀ p q : T,
      HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
        (fun y => u y+t • hor (b y)) (fun y => v y+t • vert (b y))
        (fun y => w y+t*(-2*(1+s*w y)*b y (.inr 2))) x p q)
        (∑ i, ∑ j, e x i j*p i*q j) 0 := by
  let W := spacetime ⁻¹' Ω
  have hop : IsOpen W := opΩ.preimage spacetime.continuous
  have hreal : ContDiffOn ℝ Inf (realSolution U) W :=
    reVec.contDiff.comp_contDiffOn (hU.comp spacetime.contDiff.contDiffOn (fun _ h => h))
  apply PhysicalRightInverse.solve_metric_on (W:=W) op hop maps hu hv hreal hw he es ha hp ht
  intro x hx
  have diffU := (hU.contDiffAt (opΩ.mem_nhds (maps hx))).differentiableAt (by simp [CauchyToMetric.Inf])
  apply real_evolves diffU
  by_cases h : 0 ≤ (observation x).1
  · exact evolves_slab diffU hL ⟨h,(slab x hx).2⟩ _ _ (pos x hx h)
  · have hh := le_of_not_ge h
    exact evolves_slab diffU (neg_lt_zero.mpr hL) ⟨(slab x hx).1,hh⟩ _ _ (neg x hx hh)

#print axioms solve_on
#print axioms real_evolves
end
end Schlafli.RealCauchyRightInverse
