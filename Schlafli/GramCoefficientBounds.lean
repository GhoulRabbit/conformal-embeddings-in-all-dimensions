import Schlafli.GramPhysicalTime

namespace Schlafli.GramCoefficientBounds
open GramPhysicalTime GeometricGramAngular GramPhysicalRegularity GeometricFourierControl
open FrequencyGain ThreePolynomialEnergy PhysicalGalerkin
open scoped ContDiff
noncomputable section

private def readEntry (a : Fin 2) (i j : Fin 3) : Matrices →L[ℝ] ℂ :=
  let pr₁ : Matrices →L[ℝ] (Fin 3 → Fin 3 → ℝ) := ContinuousLinearMap.proj a
  let pr₂ : (Fin 3 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
  let pr₃ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  Complex.ofRealCLM.comp (pr₃.comp (pr₂.comp pr₁))

private theorem read_bound (a : Fin 2) (i j : Fin 3) (A : Matrices) :
    ‖readEntry a i j A‖ ≤ ‖A‖ := by
  change ‖((A a i j : ℝ) : ℂ)‖ ≤ ‖A‖
  rw [Complex.norm_real]
  exact (norm_le_pi_norm (A a i) j).trans ((norm_le_pi_norm (A a) i).trans (norm_le_pi_norm A a))

private theorem read_iterated (a : Fin 2) (i j : Fin 3) (A : ℝ → Matrices)
    (hA : ContDiff ℝ ∞ A) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => readEntry a i j (A s)) t = readEntry a i j (iteratedDeriv n A t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have eq := funext ih
    rw [iteratedDeriv_succ,iteratedDeriv_succ,eq]
    have ha := hA.differentiable_iteratedDeriv n (by exact_mod_cast (WithTop.coe_lt_top n : (n : ℕ∞) < ⊤))
    exact ((readEntry a i j).hasFDerivAt.comp_hasDerivAt t (ha t).hasDerivAt).deriv

theorem plane_real (D : Family) (t : ℝ) (a : Fin 2) (cd : ∀ i j, Continuous (fun y => D t a y i j))
    (i j : Fin 3) (x y : ℝ) :
    planeEntry (realBlock (D t a) cd) i j x y = readEntry a i j (lifted (D t) x y) := by
  simp [planeEntry,PhysicalGeneratorBridgeSymbol.plane,PhysicalGeneratorBridge.entries,
    realBlock,readEntry,lifted]

theorem raw_entries (D : Family) (t : ℝ)
    (hs : ContDiff ℝ ∞ (lifted (D t)).uncurry) (a : Fin 2) (cd : ∀ i j, Continuous (fun y => D t a y i j))
    (M : ℝ) (jets : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      ‖derivatives 4 (fun s => lifted (D t) s y) x‖ ≤ M ∧ ‖derivatives 4 (fun s => lifted (D t) x s) y‖ ≤ M) :
    EntryFour (realBlock (D t a) cd) M := by
  intro i j
  have eq : planeEntry (realBlock (D t a) cd) i j = (fun x y => readEntry a i j (lifted (D t) x y)) :=
    funext (fun x => funext (fun y => plane_real D t a cd i j x y))
  rw [eq]
  have sx (y : ℝ) : ContDiff ℝ ∞ (fun u => lifted (D t) u y) := hs.comp (contDiff_id.prodMk contDiff_const)
  have sy (x : ℝ) : ContDiff ℝ ∞ (fun u => lifted (D t) x u) := hs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨(readEntry a i j).contDiff.comp (hs.of_le
    (WithTop.coe_le_coe.mpr (le_top : (4:ℕ∞) ≤ ⊤))),?_,?_,?_,?_,?_⟩
  · intro y x
    change ((D t a (↑(x+1),↑y) i j : ℝ) : ℂ) = ((D t a (↑x,↑y) i j : ℝ) : ℂ)
    rw [AddCircle.coe_add_period]
  · intro x y
    change ((D t a (↑x,↑(y+1)) i j : ℝ) : ℂ) = ((D t a (↑x,↑y) i j : ℝ) : ℂ)
    rw [AddCircle.coe_add_period]
  · intro x hx y hy
    exact (read_bound _ _ _ _).trans ((norm_le_pi_norm (derivatives 4 (fun s => lifted (D t) s y) x) (0 : Fin 5)).trans
      (jets x hx y hy).1)
  · intro y hy x hx
    rw [read_iterated a i j _ (sx y)]
    exact (read_bound _ _ _ _).trans ((norm_le_pi_norm (derivatives 4 (fun s => lifted (D t) s y) x) (4 : Fin 5)).trans
      (jets x hx y hy).1)
  · intro x hx y hy
    rw [read_iterated a i j _ (sy x)]
    exact (read_bound _ _ _ _).trans ((norm_le_pi_norm (derivatives 4 (fun s => lifted (D t) x s) y) (4 : Fin 5)).trans
      (jets x hx y hy).2)

#print axioms raw_entries
end
end Schlafli.GramCoefficientBounds
