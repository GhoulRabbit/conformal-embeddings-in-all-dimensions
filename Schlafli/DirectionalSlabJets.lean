import Schlafli.DirectionalJetWords
import Schlafli.DifferentiatedGalerkinMixedEquation

namespace Schlafli.DirectionalSlabJets
open Set Filter SpatialJetCalculus SpatialJetSmooth SpatialJetGradient SmoothGalerkinLimit
open DirectionalJetWords
open scoped Topology ContDiff
noncomputable section

private theorem open_region {a b : ℝ} : IsOpen (region a b) := isOpen_Ioo.prod isOpen_univ

private theorem spatial_entry {a b : ℝ} (ab : a≤b) (U : Family a b) (tower : Tower U)
    (sm : smooth ab ∞ U) (j : Fin 2) (s : Word) :
    EqOn (dir (axis j.succ) (lift ab (U s))) (lift ab (U (j::s))) (region a b) := by
  rintro ⟨t,x⟩ hx
  have di := ((sm s).contDiffAt (open_region.mem_nhds hx)).differentiableAt (by simp)
  have ins := (hasFDerivAt_const t x (𝕜:=ℝ)).prodMk (hasFDerivAt_id x (𝕜:=ℝ))
  have eq := (di.hasFDerivAt.comp x ins).unique (gradient U tower s (projIcc a b ab t) x)
  fin_cases j
  · have e := congrArg (fun L : (ℝ×ℝ) →L[ℝ] ℂ => L (1,0)) eq
    simpa [dir,axis,grad2,lift,SmoothGalerkinLimitPDE.slice,Function.comp_def] using e
  · have e := congrArg (fun L : (ℝ×ℝ) →L[ℝ] ℂ => L (0,1)) eq
    simpa [dir,axis,grad2,lift,SmoothGalerkinLimitPDE.slice,Function.comp_def] using e

/-- The actual continuous torus jet tower returns the ordinary spatial
directional derivatives, with their unnormalized real coordinate directions. -/
theorem spatial_word {a b : ℝ} (ab : a≤b) (U : Family a b) (tower : Tower U)
    (sm : smooth ab ∞ U) (s : Word) :
    EqOn (word (s.map (axis ∘ Fin.succ)) (lift ab (U []))) (lift ab (U s)) (region a b) := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons j s ih =>
    exact (dir_congr open_region ih (axis j.succ)).trans (spatial_entry ab U tower sm j s)

private theorem word_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set DirectionalJetWords.P} (op : IsOpen Ω) {f g : DirectionalJetWords.P → F}
    (h : EqOn f g Ω) (s : List DirectionalJetWords.P) : EqOn (word s f) (word s g) Ω := by
  induction s with
  | nil => exact h
  | cons j s ih => exact dir_congr op ih j

theorem time_word {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : DirectionalJetWords.P → F) (sm : ContDiffOn ℝ ∞ f (region a b))
    (q : ℕ) (x : ℝ×ℝ) (t : ℝ) (ht : t∈Ioo a b) :
    word (List.replicate q (axis 0)) f (t,x) = iteratedDeriv q (fun r => f (r,x)) t := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    let g := word (List.replicate q (axis 0)) f
    have mem : (t,x) ∈ region a b := ⟨ht,mem_univ _⟩
    have d := ((word_smooth open_region sm (List.replicate q (axis 0))).contDiffAt
      (open_region.mem_nhds mem)).differentiableAt (by simp)
    have h : HasDerivAt (fun r : ℝ => g (r,x)) (dir (axis 0) g (t,x)) t :=
      d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have loc : (fun r : ℝ => g (r,x)) =ᶠ[𝓝 t] iteratedDeriv q (fun r => f (r,x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact ih r hr
    rw [List.replicate_succ,word_cons,iteratedDeriv_succ]
    exact h.deriv.symm.trans loc.deriv_eq

/-- The sorted full Cartesian word is exactly the time jet of the same spatial
slab field that occurs in elimination of mixed derivatives by the actual PDE. -/
theorem mixed {a b : ℝ} (ab : a≤b) (U : Family a b) (tower : Tower U) (sm : smooth ab ∞ U)
    (q : ℕ) (s : Word) (x : ℝ×ℝ) (t : ℝ) (ht : t∈Ioo a b) :
    word (List.replicate q (axis 0)) (word (s.map (axis ∘ Fin.succ)) (lift ab (U []))) (t,x) =
      DifferentiatedGalerkinMixedEquation.jet ab x q (U s) t :=
  (word_congr open_region (spatial_word ab U tower sm s) _ (show (t,x)∈region a b from ⟨ht,mem_univ _⟩)).trans
    (time_word (lift ab (U s)) (sm s) q x t ht)

theorem arbitrary {a b : ℝ} (ab : a≤b) (U : Family a b) (tower : Tower U) (sm : smooth ab ∞ U)
    (s : List (Fin 3)) (x : ℝ×ℝ) (t : ℝ) (ht : t∈Ioo a b) :
    word (s.map axis) (lift ab (U [])) (t,x) =
      DifferentiatedGalerkinMixedEquation.jet ab x (s.count 0) (U (spatial s)) t :=
  (time_first open_region (sm []) s (show (t,x)∈region a b from ⟨ht,mem_univ _⟩)).trans
    (mixed ab U tower sm _ _ x t ht)

#print axioms mixed
#print axioms arbitrary
end
end Schlafli.DirectionalSlabJets
