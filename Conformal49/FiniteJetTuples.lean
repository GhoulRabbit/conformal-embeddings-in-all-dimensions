import Conformal49.FiniteJetCalculus

/-! Supremum norms on a finite tuple pass componentwise jet estimates
through unchanged, including order zero. -/
namespace Conformal49.FiniteJetTuples
open Set Filter PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pair {U : Set X} (uo : IsOpen U) {f : X → E} {g : X → F}
    (sf : ContDiffOn ℝ ∞ f U) (sg : ContDiffOn ℝ ∞ g U) (n : ℕ) {A B : ℝ}
    (an : 0 ≤ A) (jf : JetsOn U f n A) (jg : JetsOn U g n B) :
    JetsOn U (fun x => (f x,g x)) n (max A B) := by
  let h (x : X) := (f x,g x)
  have sh : ContDiffOn ℝ ∞ h U := sf.prodMk sg
  intro k hk x hx
  have order : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have atx := sh.contDiffAt (uo.mem_nhds hx)
  have p := (ContinuousLinearMap.fst ℝ E F).iteratedFDeriv_comp_left atx order
  have q := (ContinuousLinearMap.snd ℝ E F).iteratedFDeriv_comp_left atx order
  apply ContinuousMultilinearMap.opNorm_le_bound (an.trans (le_max_left ..))
  intro v
  have v₁ := congrArg (fun D : X [×k]→L[ℝ] E => D v) p
  have v₂ := congrArg (fun D : X [×k]→L[ℝ] F => D v) q
  change (iteratedFDeriv ℝ k f x) v = ((iteratedFDeriv ℝ k h x) v).1 at v₁
  change (iteratedFDeriv ℝ k g x) v = ((iteratedFDeriv ℝ k h x) v).2 at v₂
  change max ‖((iteratedFDeriv ℝ k h x) v).1‖ ‖((iteratedFDeriv ℝ k h x) v).2‖ ≤ _
  rw [← v₁,← v₂]
  have pn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (v i))
  exact max_le (((iteratedFDeriv ℝ k f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((jf k hk x hx).trans (le_max_left ..)) pn))
    (((iteratedFDeriv ℝ k g x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((jg k hk x hx).trans (le_max_right ..)) pn))

theorem tuple {ι : Type} [Fintype ι] {U : Set X} (uo : IsOpen U) (f : ι → X → E)
    (sf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (n : ℕ) {A : ℝ} (an : 0 ≤ A)
    (jets : ∀ i, JetsOn U (f i) n A) : JetsOn U (fun x i => f i x) n A := by
  let h (x : X) (i : ι) := f i x
  have sh : ContDiffOn ℝ ∞ h U := contDiffOn_pi.mpr sf
  intro k hk x hx
  have order : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  apply ContinuousMultilinearMap.opNorm_le_bound an
  intro v
  have pn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (v i))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg an pn)).mpr
  intro i
  let ev : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj i
  have d := ev.iteratedFDeriv_comp_left (sh.contDiffAt (uo.mem_nhds hx)) order
  have b := congrArg (fun D : X [×k]→L[ℝ] E => D v) d
  change (iteratedFDeriv ℝ k (f i) x) v = ((iteratedFDeriv ℝ k h x) v) i at b
  rw [← b]
  exact ((iteratedFDeriv ℝ k (f i) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (jets i k hk x hx) pn)

theorem derivative {U : Set X} {f : X → E} (n : ℕ) {M : ℝ} (bound : JetsOn U f (n+1) M) :
    JetsOn U (fderiv ℝ f) n M := by
  intro k hk x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact bound (k+1) (Nat.succ_le_succ hk) x hx

end
end Conformal49.FiniteJetTuples
