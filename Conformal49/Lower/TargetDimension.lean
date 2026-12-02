import Conformal49.Lower.Obstruction

/-! Zero extension of Euclidean conformal realizations and simultaneous lower bounds. -/
namespace Conformal49.Sharpness
open Set
open scoped ContDiff BigOperators
noncomputable section

/-- A local smooth Euclidean conformal Gram representation around the origin. -/
def LocalGram (g : E → Matrix (Fin 4) (Fin 4) ℝ) (Ω : Set E) (n : ℕ) : Prop :=
  ∃ (U : Set E) (F : E → Fin n → ℝ) (a : E → ℝ),
    IsOpen U ∧ (0:E) ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ a U ∧
    (∀ x ∈ U, 0 < a x) ∧ ∀ x ∈ U, ∀ v w : E,
      (∑ t : Fin n, fderiv ℝ F x v t * fderiv ℝ F x w t) =
        a x * (∑ i : Fin 4, ∑ j : Fin 4, g x i j * v i * w j)

def extend (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.cases 0
    (fun t => ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) t) i

theorem gram_succ {g : E → Matrix (Fin 4) (Fin 4) ℝ} {Ω : Set E} {n : ℕ}
    (h : LocalGram g Ω n) : LocalGram g Ω (n+1) := by
  obtain ⟨U,F,a,hU,h0,hs,hF,ha,hp,he⟩ := h
  refine ⟨U,extend n ∘ F,a,hU,h0,hs,(extend n).contDiff.comp_contDiffOn hF,ha,hp,?_⟩
  intro x hx v w
  have dF := (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_comp x (extend n).differentiableAt dF, (extend n).fderiv]
  simpa [Fin.sum_univ_succ, extend] using he x hx v w

theorem gram_mono {g : E → Matrix (Fin 4) (Fin 4) ℝ} {Ω : Set E} {n m : ℕ}
    (hn : n ≤ m) (h : LocalGram g Ω n) : LocalGram g Ω m := by
  induction hn with
  | refl => exact h
  | step _ ih => exact gram_succ ih

/-- One polynomial metric precludes smooth conformal immersions into all Euclidean
targets of dimension at most eight, simultaneously. -/
theorem polynomial_germ_lower_bound :
    ∃ (Ω : Set E) (g : E → Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen Ω ∧ (0:E) ∈ Ω ∧
      (∀ i j, ∃ P : MvPolynomial (Fin 4) ℝ, ∀ x, g x i j = MvPolynomial.eval x P) ∧
      (∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) univ) ∧ (∀ x ∈ Ω, (g x).PosDef) ∧
      ∀ n ≤ 8, ¬ LocalGram g Ω n := by
  obtain ⟨Ω,g,ho,hz,hpoly,han,hpd,h8⟩ := polynomial_germ_no_conformal_eight
  exact ⟨Ω,g,ho,hz,hpoly,han,hpd,fun _ hn h => h8 (gram_mono hn h)⟩

end
end Conformal49.Sharpness

#print axioms Conformal49.Sharpness.polynomial_germ_lower_bound

