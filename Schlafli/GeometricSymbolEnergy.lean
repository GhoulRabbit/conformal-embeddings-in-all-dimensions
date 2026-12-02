import Schlafli.FiniteHilbertEnergy

namespace Schlafli.GeometricSymbolEnergy
noncomputable section
open Set FourierSchur CutoffCommutator GalerkinCoercivity FiniteHilbertEnergy
open ThreeMovingPencil ThreeMovingGeometry SpatialAdjoint ThreePolynomialEnergy Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def radius4 := ∑' d, latticeWeight 4 d

private theorem radius4_nonneg : 0 ≤ radius4 := tsum_nonneg (latticeWeight_nonneg 4)

theorem sym_kernel_bound (W : Finset Freq) (base : Freq → E →L[ℂ] E)
    (Δ : Kernel E) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ref : ∀ m, ‖base m‖ ≤ M) (diff : ∀ d k, ‖Δ d k‖ ≤ C*latticeWeight 4 d)
    (u : Freq → E) :
    mass W (applyK W (symKernel base Δ) u) ≤ ((M+C)*radius4)^2 * mass W u := by
  apply polynomial_lattice_l2 (by decide : 3 ≤ 4) (add_nonneg hM hC)
  intro m _ k _
  have hd : ‖(if k=m then base m else 0 : E →L[ℂ] E)‖ ≤ M*latticeWeight 4 (m-k) := by
    by_cases eq : k=m
    · subst k; simpa [latticeWeight] using ref m
    · simp only [if_neg eq,norm_zero]; exact mul_nonneg hM (latticeWeight_nonneg _ _)
  exact (norm_add_le _ _).trans ((add_le_add hd (sym_decay Δ diff m k)).trans_eq (by ring))

omit [CompleteSpace E] in
theorem sym_time_bound (W : Finset Freq) (D : Kernel E) {M : ℝ} (hm : 0 ≤ M)
    (dec : ∀ m ∈ W, ∀ k ∈ W, ‖D m k‖ ≤ M*latticeWeight 4 (m-k)) (u : Freq → E) :
    quadratic W u (applyK W D u) ≤ (M*radius4)*mass W u := by
  have lb : mass W (applyK W D u) ≤ (M*radius4)^2*mass W u :=
    polynomial_lattice_l2 (by decide : 3 ≤ 4) hm W W _ dec u
  have h := cross W D u u (mul_nonneg hm radius4_nonneg) lb
  linarith only [h]

private theorem gram_cont : Continuous gram := by
  have cB : Continuous centered := by
    apply continuous_matrix; intro i j
    unfold centered shift meanTrace; split <;> fun_prop
  have cp : Continuous pc := (show Continuous quadCoeff by unfold quadCoeff; fun_prop).comp cB
  have cq : Continuous qc := cB.matrix_det
  have actC (P : Mat → Mat) (x : Mat → Point) (p : Continuous P) (h : Continuous x) :
      Continuous (fun M => act (P M) (x M)) := by
    apply continuous_pi; intro i
    unfold act
    have e (j : Fin 3) := Continuous.matrix_elem p i j
    have v (j : Fin 3) := (continuous_apply j).comp h
    exact (((e 0).mul (v 0)).add ((e 1).mul (v 1))).add ((e 2).mul (v 2))
  have xy (i : Fin 3) := actC centered (fun _ => basisVector i) cB continuous_const
  have xyz (i : Fin 3) := actC centered (fun M => act (centered M) (basisVector i)) cB (xy i)
  have xy' (i j : Fin 3) := (continuous_apply j).comp (xy i)
  have xyz' (i j : Fin 3) := (continuous_apply j).comp (xyz i)
  have C (i j k : Fin 3) : Continuous (fun M => component (centered M) (pc M) (qc M)
      (basisVector i) (basisVector j) k) := by
    unfold component pairing
    convert (((((cp.pow 2).mul continuous_const).mul continuous_const).add
      ((continuous_const.mul cq).mul ((continuous_const.mul (xy' j k)).add ((xy' i k).mul continuous_const)))).sub
      (cp.mul ((continuous_const.mul (xyz' j k)).add ((xyz' i k).mul continuous_const)))).add
      (((continuous_const.mul cp).mul (xy' i k)).mul (xy' j k)) |>.add
      ((continuous_const.mul (xyz' i k)).mul (xyz' j k)) using 1
  apply continuous_matrix; intro i j
  exact ((C i j 0).add (C i j 1)).add (C i j 2)

private theorem op_cont : Continuous operator := by
  let T : Matrix I I ℂ →ₗ[ℂ] (Hilbert →L[ℂ] Hilbert) :=
    ((Matrix.toEuclideanLin (𝕜:=ℂ) (m:=I) (n:=I)).trans LinearMap.toContinuousLinearMap).toLinearMap
  have cm : Continuous complexMatrix := by
    apply continuous_matrix; intro i j
    exact Complex.continuous_ofReal.comp (Continuous.matrix_elem continuous_id i j)
  exact T.continuous_of_finiteDimensional.comp cm

theorem reference_bounded (z : Jet) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d ∈ directions, ‖operator (gram (normalized z d))‖ ≤ M := by
  have c : Continuous (fun d => ‖operator (gram (normalized z d))‖) :=
    (op_cont.comp (gram_cont.comp (normalized_continuous.comp
      (continuous_const.prodMk continuous_id)))).norm
  obtain ⟨M,hM⟩ := (directions_compact.image c).bddAbove
  exact ⟨max 0 M,le_max_left _ _,fun d hd => (hM ⟨d,hd,rfl⟩).trans (le_max_right _ _)⟩

def geometricField {ι : Type*} [Fintype ι] (z : Jet) (w : Freq → Transverse)
    (B : ι → Hilbert →L[ℂ] Hilbert) (f : ι → FrequencyGain.Direction → ℝ → ℝ → ℂ) :=
  symKernel (fun k => operator (gram (normalized z (w k))))
    (fun a k => FrequencyGain.symbolCoeff B f a (w k))

/-- Both lower and upper constants come from the geometric reference and
physical C⁴ bounds. They apply to every Galerkin window including its zero mode. -/
theorem uniform_fields {ι : Type*} [Fintype ι] (z : Jet) (hz : Good z) (w : Freq → Transverse)
    (hw : ∀ k, w k ∈ directions) (B : ι → Hilbert →L[ℂ] Hilbert) (C : ι → ℝ)
    (hc : ∀ i, 0 ≤ C i) (small : (∑ i, C i*‖B i‖)*radius4 ≤ 81/1600) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (f : ι → FrequencyGain.Direction → ℝ → ℝ → ℂ),
      (∀ i k, FrequencyGain.PeriodicFour (f i (w k)) (C i)) →
      ∀ (W : Finset Freq) (u : Freq → Hilbert),
        (81/1600:ℝ)*mass W u ≤ quadratic W u (applyK W (geometricField z w B f) u) ∧
        mass W (applyK W (geometricField z w B f) u) ≤ M^2*mass W u := by
  obtain ⟨R,hR,ref⟩ := reference_bounded z
  have m := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_nonneg (hc i) (norm_nonneg (B i)))
  refine ⟨(R+∑ i, C i*‖B i‖)*radius4,mul_nonneg (add_nonneg hR m) radius4_nonneg,?_⟩
  intro f h W u
  constructor
  · rw [geometricField,geometric_energy]
    exact from_periodic_fields W z hz w hw B f C hc h small u
  · exact sym_kernel_bound W _ _ hR m (fun k => ref _ (hw k))
      (fun a k => FrequencyGain.symbolCoeff_decay B f C a (w k) (fun i => h i k)) u

#print axioms uniform_fields
#print axioms sym_time_bound
end
end Schlafli.GeometricSymbolEnergy