import Schlafli.DifferentiatedGalerkinRawChosen

namespace Schlafli.DifferentiatedGalerkinFiniteOrder
open Set PhysicalGalerkin SpatialJetCalculus DifferentiatedGalerkinMixedWords DifferentiatedGalerkinMixedEquation
open DifferentiatedGalerkinMixedGrowth DifferentiatedGalerkinData DifferentiatedGalerkinSobolev
open DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinLimit
open SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitJets SmoothGalerkinLimitDataJets
open SmoothGalerkinLimitSpectral SpatialJetSmooth SpatialJetGradient
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed TorusEvolutionEnergy
open DifferentiatedGalerkinTimeIntegral DifferentiatedGalerkinStageSlope DifferentiatedGalerkinChosen
open scoped ContDiff Topology
noncomputable section

private theorem truncate (J : ℕ) (A : ℕ → Entry → Word → ℂ) (f : ℕ → Comps → Word → ℂ)
    (U : Comps → Word → ℂ) (v : Term) (ord : weight v≤J) :
    eval A f U v=eval (fun q e s => if q+s.length≤J then A q e s else 0)
      (fun q i s => if q+s.length≤J then f q i s else 0) (fun i s => if s.length≤J then U i s else 0) v := by
  induction v with
  | zero => rfl
  | state i s => simp [eval,show s.length≤J from ord]
  | force q i s => simp [eval,show q+s.length≤J from ord]
  | add x y hx hy =>
    change max _ _≤_ at ord
    rw [eval,eval,hx ((le_max_left _ _).trans ord),hy ((le_max_right _ _).trans ord)]
  | coeff q e s x ih =>
    change q+s.length+weight x≤J at ord
    rw [eval,eval,if_pos (by omega),ih (by omega)]

/-- At fixed total order j, the time elimination never needs any higher
coefficient, forcing or spatial derivative of the solution. -/
theorem stages_at {a b : ℝ} (ab : a≤b) {I : Type*} (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (A : I → Fin 2 → Comps → Comps → Family a b) (B : I → Comps → Comps → Family a b)
    (f U : I → Comps → Family a b) (J q : ℕ) (i : Comps) (s : Word) (ord : q+s.length≤J)
    (eqn : ∀ n x t, t∈Ioo a b → jet ab x q (U n i s) t =
      value ab x (A n) (B n) (f n) (U n) (iterate q (.state i s)) t)
    (ca : ∀ p e (w : Word), p+w.length≤J → Bound T (fun _ => 1) a b (p+w.length)
      (fun n x => jet ab x p (ent (A n) (B n) e w)))
    (cf : ∀ p j (w : Word), p+w.length≤J → Bound T h a b (p+w.length) (fun n x => jet ab x p (f n j w)))
    (cu : ∀ j (w : Word), w.length≤J → Bound T h a b w.length (fun n x => axis ab x (U n j w))) :
    Bound T h a b (q+s.length) (fun n x => jet ab x q (U n i s)) := by
  let Obs := I × (ℝ×ℝ) × {t : ℝ // t∈Ioo a b}
  let α := fun (v : Obs) p e w => jet ab v.2.1 p (ent (A v.1) (B v.1) e w) v.2.2.val
  let φ := fun (v : Obs) p j w => jet ab v.2.1 p (f v.1 j w) v.2.2.val
  let υ := fun (v : Obs) j w => axis ab v.2.1 (U v.1 j w) v.2.2.val
  let y := iterate q (.state i s)
  have deg : weight y≤q+s.length := by simpa [y,weight,Nat.add_comm] using weight_iterate q (.state i s)
  let α' := fun v p e (w : Word) => if p+w.length≤J then α v p e w else 0
  let φ' := fun v p j (w : Word) => if p+w.length≤J then φ v p j w else 0
  let υ' := fun v j (w : Word) => if w.length≤J then υ v j w else 0
  obtain ⟨C,cpos,est⟩ := growth (I:=Obs) (fun v => T v.1) (fun v => h v.1) (fun v => ht v.1) (fun v => hh v.1)
    α' φ' υ' (fun p e w => by
      by_cases hw : p+w.length≤J
      · obtain ⟨C,c,b⟩ := ca p e w hw
        exact ⟨C,c,fun v => by simpa [α',α,hw] using b v.1 v.2.1 v.2.2.val v.2.2.property⟩
      · exact ⟨0,le_rfl,by simp [α',hw]⟩)
    (fun p j w => by
      by_cases hw : p+w.length≤J
      · obtain ⟨C,c,b⟩ := cf p j w hw
        exact ⟨C,c,fun v => by simpa [φ',φ,hw] using b v.1 v.2.1 v.2.2.val v.2.2.property⟩
      · exact ⟨0,le_rfl,by simp [φ',hw]⟩)
    (fun j w => by
      by_cases hw : w.length≤J
      · obtain ⟨C,c,b⟩ := cu j w hw
        exact ⟨C,c,fun v => by simpa [υ',υ,hw] using b v.1 v.2.1 v.2.2.val v.2.2.property⟩
      · exact ⟨0,le_rfl,by simp [υ',hw]⟩) y
  refine ⟨C,cpos,fun n x t ti => ?_⟩
  let v : Obs := (n,x,⟨t,ti⟩)
  change ‖jet ab x q (U n i s) t‖≤_
  rw [eqn n x t ti]
  change ‖eval (α v) (φ v) (υ v) y‖≤_
  rw [truncate J _ _ _ _ (deg.trans ord)]
  exact (est v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ht n) deg) cpos) (hh n))

#print axioms stages_at
end
end Schlafli.DifferentiatedGalerkinFiniteOrder
