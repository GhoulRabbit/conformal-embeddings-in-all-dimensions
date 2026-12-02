import Schlafli.FrequencyGain
import Schlafli.CutoffCommutator
import Schlafli.SpatialAdjoint

namespace Schlafli.GalerkinCoercivity
open scoped InnerProductSpace
open Matrix FourierSchur CutoffCommutator ThreeMovingPencil ThreeMovingGeometry SpatialAdjoint
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def mass (S : Finset Freq) (u : Freq → E) := ∑ k ∈ S, ‖u k‖^2
def quadratic (S : Finset Freq) (u v : Freq → E) :=
  ∑ k ∈ S, (⟪u k, v k⟫_ℂ).re

omit [CompleteSpace E] in
private theorem schur_form (S : Finset Freq) (u : Freq → E) (K : Freq → Freq → E →L[ℂ] E)
    {C : ℝ} (hC : 0 ≤ C) (hk : ∀ m ∈ S, ∀ k ∈ S, ‖K m k‖ ≤ C*latticeWeight 4 (m-k)) :
    |quadratic S u (fun m => ∑ k ∈ S, K m k (u k))| ≤
      (C * ∑' j, latticeWeight 4 j) * mass S u := by
  let v (m : Freq) := ∑ k ∈ S, K m k (u k)
  let L := C * ∑' j, latticeWeight 4 j
  have hL : 0 ≤ L := mul_nonneg hC (tsum_nonneg (latticeWeight_nonneg 4))
  have hm : 0 ≤ mass S u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have H : mass S v ≤ L^2 * mass S u :=
    polynomial_lattice_l2 (by decide : 3 ≤ 4) hC S S K hk u
  have q : |quadratic S u v| ≤ ∑ m ∈ S, ‖u m‖*‖v m‖ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun m _ => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have cs : (∑ m ∈ S, ‖u m‖*‖v m‖)^2 ≤ mass S u * mass S v :=
    Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have pos : 0 ≤ ∑ m ∈ S, ‖u m‖*‖v m‖ := Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply q.trans
  have hh := cs.trans (mul_le_mul_of_nonneg_left H hm)
  change _ ≤ L * mass S u
  nlinarith only [hh, mul_nonneg hL hm, pos, sq_nonneg ((∑ m ∈ S, ‖u m‖*‖v m‖)-L*mass S u)]

/-- Symmetric Fourier quantization, with the constant-in-space reference part
separated from the Fourier coefficients of the varying part. -/
def action (S : Finset Freq) (base : Freq → E →L[ℂ] E) (Δ : Freq → Freq → E →L[ℂ] E)
    (u : Freq → E) (m : Freq) :=
  base m (u m) + ∑ k ∈ S, symCell Δ m k (u k)

theorem perturbed (S : Finset Freq) (base : Freq → E →L[ℂ] E) (Δ : Freq → Freq → E →L[ℂ] E)
    (u : Freq → E) {c C : ℝ} (hC : 0 ≤ C)
    (ref : ∀ m ∈ S, ∀ a : E, c*‖a‖^2 ≤ (⟪a, base m a⟫_ℂ).re)
    (delta : ∀ a k, ‖Δ a k‖ ≤ C*latticeWeight 4 a) :
    (c-C*∑' d, latticeWeight 4 d) * mass S u ≤ quadratic S u (action S base Δ u) := by
  have base_bound : c * mass S u ≤ quadratic S u (fun m => base m (u m)) := by
    unfold mass quadratic; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm => ref m hm (u m)
  have err := schur_form S u (symCell Δ) hC (fun m _ k _ => sym_decay Δ delta m k)
  have eq : quadratic S u (action S base Δ u) =
      quadratic S u (fun m => base m (u m)) + quadratic S u (fun m => ∑ k ∈ S, symCell Δ m k (u k)) := by
    simp only [quadratic,action,inner_add_right,Complex.add_re,Finset.sum_add_distrib]
  rw [eq,sub_mul]
  linarith only [base_bound,(abs_le.mp err).1]

/-- A single lower bound for every finite spatial window of the complex
geometric system, including the zero mode if included in the window. -/
theorem geometric (S : Finset Freq) (z : Jet) (hz : Good z) (w : Freq → Transverse)
    (hw : ∀ k, w k ∈ directions) (Δ : Freq → Freq → Hilbert →L[ℂ] Hilbert) (u : Freq → Hilbert)
    {C : ℝ} (hC : 0 ≤ C) (delta : ∀ a k, ‖Δ a k‖ ≤ C*latticeWeight 4 a)
    (small : C*∑' d, latticeWeight 4 d ≤ 81/1600) :
    (81/1600:ℝ)*mass S u ≤ quadratic S u
      (action S (fun k => operator (gram (normalized z (w k)))) Δ u) := by
  apply (mul_le_mul_of_nonneg_right (show (81/1600:ℝ) ≤ 81/800-C*∑' d, latticeWeight 4 d by linarith)
    (show 0 ≤ mass S u from Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
  exact perturbed S _ Δ u hC (fun k _ a => hilbert_coercive z hz (w k) (hw k) a) delta

/-- The perturbation kernel is the actual matrix of double Fourier integrals
of the spatial symbol. Smallness here is measured solely by the values and
pure fourth spatial derivatives of the entry fields, uniformly in frequency. -/
theorem from_periodic_fields {ι : Type*} [Fintype ι] (S : Finset Freq)
    (z : Jet) (hz : Good z) (w : Freq → Transverse) (hw : ∀ k, w k ∈ directions)
    (B : ι → Hilbert →L[ℂ] Hilbert) (f : ι → FrequencyGain.Direction → ℝ → ℝ → ℂ)
    (C : ι → ℝ) (hc : ∀ i, 0 ≤ C i)
    (reg : ∀ i k, FrequencyGain.PeriodicFour (f i (w k)) (C i))
    (small : (∑ i, C i*‖B i‖)*(∑' d, latticeWeight 4 d) ≤ 81/1600) (u : Freq → Hilbert) :
    (81/1600:ℝ)*mass S u ≤ quadratic S u
      (action S (fun k => operator (gram (normalized z (w k))))
        (fun d k => FrequencyGain.symbolCoeff B f d (w k)) u) := by
  apply geometric S z hz w hw _ u (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (norm_nonneg _)) _ small
  intro a k
  exact FrequencyGain.symbolCoeff_decay B f C a (w k) (fun i => reg i k)

#print axioms from_periodic_fields
#print axioms geometric
end
end Schlafli.GalerkinCoercivity


