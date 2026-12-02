import Schlafli.PhysicalStageReconstruction
import Schlafli.DifferentiatedGalerkinChartChosen

namespace Schlafli.DifferentiatedGalerkinReconstructionFinite
open Set ParameterVariation PhysicalGalerkin SpatialJetSmooth SpatialJetCalculus
open RealCauchyRightInverse TorusCauchyRightInverse ActualReconstructionBounds
open ThreeMovingPencil MovingMetricIdentity MovingEvolution DifferentiatedGalerkinMixedGrowth MeasureTheory
open CoordinateMultilinearNorm CoordinateFrechetWords DifferentiatedGalerkinMixedEquation
open PhysicalStageReconstruction
open scoped ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4000

theorem frechet {I : Type*} {a b : ℝ} (ab : a≤b) (U : I → Family a b)
    (tower : ∀ i, Tower (U i)) (sm : ∀ i, smooth ab ∞ (U i))
    (T h : I → ℝ)
    (j : ℕ) (mixed : ∀ q (s : Word), q+s.length=j → DifferentiatedGalerkinMixedGrowth.Bound T h a b (q+s.length)
       (fun i x => DifferentiatedGalerkinMixedEquation.jet ab x q (U i s))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p, p ∈ region a b →
      ‖iteratedFDeriv ℝ j (lift ab (U i [])) p‖ ≤ C*(T i)^j*h i := by
  classical
  let index (w : Fin j → Fin 3) := List.ofFn w
  have size (w : Fin j → Fin 3) : (index w).count 0+(DirectionalJetWords.spatial (index w)).length=j := by
    rw [DirectionalJetWords.time_space_length,List.length_ofFn]
  choose term hA upper using fun w => mixed ((index w).count 0) (DirectionalJetWords.spatial (index w)) (size w)
  refine ⟨∑ w, term w,Finset.sum_nonneg (fun _ _ => hA _),fun i p hp => ?_⟩
  obtain ⟨t,x⟩ := p
  apply (basis_bound (iteratedFDeriv ℝ j (lift ab (U i [])) (t,x))).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  have align : (index w).map DirectionalJetWords.axis = List.ofFn (fun l => CoordinateMultilinearNorm.axis (w l)) := by
    dsimp [index]; rw [List.map_ofFn]; rfl
  have ent := CoordinateFrechetWords.entries (isOpen_Ioo.prod isOpen_univ) (sm i []) j
    (fun l => CoordinateMultilinearNorm.axis (w l)) (t,x) hp
  rw [← ent,← align,DirectionalSlabJets.arbitrary ab (U i) (tower i) (sm i) _ x t hp.1]
  have z := upper w i x t hp.1
  rw [DirectionalJetWords.time_space_length,List.length_ofFn] at z
  exact z

open private Schlafli.PhysicalStageReconstruction.L Schlafli.PhysicalStageReconstruction.inside Schlafli.PhysicalStageReconstruction.vector_jet Schlafli.PhysicalStageReconstruction.affine_jet Schlafli.PhysicalStageReconstruction.solution_reg from Schlafli.PhysicalStageReconstruction

theorem solution_at {ι : Type*} (U : ι → Comps → Family 0 1) (T₀ h : ι → ℝ)
    (scale : ∀ n, 1≤T₀ n) (mass : ∀ n, 0≤h n)
    (tower : ∀ n i, Tower (U n i)) (sm : ∀ n i, smooth zero_le_one ∞ (U n i))
    (k : ℕ) (mixed : ∀ i q (s : Word), q+s.length=k → Bound T₀ h 0 1 (q+s.length)
      (fun n x => DifferentiatedGalerkinMixedEquation.jet zero_le_one x q (U n i s)))
    {R : ℝ} (hr : R≤1/6) :
    ∃ C : ℝ, 0≤C ∧ ∀ n x, x∈Metric.ball 0 R →
      ‖iteratedFDeriv ℝ k (solution (U n) ∘ MovingSection.coords) x‖ ≤ C*(T₀ n)^k*h n := by
  choose B nn bd using fun i => frechet zero_le_one (fun n => U n i)
    (fun n => tower n i) (fun n => sm n i) T₀ h k (mixed i)
  let C := ∑ i,B i
  have cm : 0≤C := Finset.sum_nonneg (fun i _ => nn i)
  refine ⟨‖reVec‖*‖Schlafli.PhysicalStageReconstruction.L‖^k*C,by positivity,fun n x hx => ?_⟩
  have hn := zero_le_one.trans (scale n)
  have z := Schlafli.PhysicalStageReconstruction.inside hr hx
  have all := Schlafli.PhysicalStageReconstruction.vector_jet (U n) (sm n) k z (mul_nonneg (mul_nonneg cm (pow_nonneg hn _)) (mass n))
    (fun i => (bd i n _ z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)) (pow_nonneg hn _)) (mass n)))
  exact (Schlafli.PhysicalStageReconstruction.affine_jet (U n) (sm n) k z).trans ((mul_le_mul_of_nonneg_left all
    (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans_eq (by ring))

theorem corrections_vary {ι : Type*} (U : ι → Comps → Family 0 1) (T₀ h : ι → ℝ)
    (scale : ∀ n, 1≤T₀ n) (mass : ∀ n, 0≤h n)
    (tower : ∀ n i, Tower (U n i)) (sm : ∀ n i, smooth zero_le_one ∞ (U n i))
    (k : ℕ) (mixed : ∀ i q (s : Word), q+s.length≤k+1 → Bound T₀ h 0 1 (q+s.length)
      (fun n x => DifferentiatedGalerkinMixedEquation.jet zero_le_one x q (U n i s)))
    {R : ℝ} (hr : R≤1/6) (s : ι→ℝ) (u : ι→T→T) (v : ι→T→N) (w : ι→T→ℝ) (e : ι→T→J3)
    (hsu : ∀ n, ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R))
    (hsv : ∀ n, ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R))
    (hsw : ∀ n, ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R))
    (hse : ∀ n i, ContDiffOn ℝ ∞ (fun x => e n x i i) (Metric.ball 0 R))
    (pos : ∀ n x, x∈Metric.ball 0 R → 0<1+s n*w n x)
    (good : ∀ n x, x∈Metric.ball 0 R → 2 < (pivot (actualJet (s n) (u n) (v n) x)).det)
    (a : ℕ) (C D : ℕ→ℝ) (cn : ∀ k,0≤C k) (dn : ∀ k,0≤D k)
    (coeff : ∀ j, j≤k → ∀ n q r x, x∈Metric.ball 0 R →
      ActualReconstructionBounds.jet j (coefficient (s n) (u n) (v n) (w n) q r) x ≤ C j*(T₀ n)^(j+a))
    (input : ∀ j, j≤k → ∀ n i x, x∈Metric.ball 0 R →
      ActualReconstructionBounds.jet j (fun y => PhysicalRightInverse.datum (s n) (w n) (e n) y i i) x ≤ D j*(T₀ n)^(j+1)*h n)
     :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x, x∈Metric.ball 0 R →
      ActualReconstructionBounds.jet k (correction (s n) (u n) (v n) (w n) (solution (U n)) (PhysicalRightInverse.datum (s n) (w n) (e n)) q) x
        ≤ B*(T₀ n)^(k+a+1)*h n := by
  let Ω := Metric.ball (0:T) R
  let H := fun n => PhysicalRightInverse.datum (s n) (w n) (e n)
  have op : IsOpen Ω := Metric.isOpen_ball
  have reg n := Schlafli.PhysicalStageReconstruction.solution_reg (U n) (sm n) hr
  have hH n i : ContDiffOn ℝ ∞ (fun y => H n y i i) Ω :=
    (hse n i).div (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul (hsw n))))
      (fun x hx => mul_ne_zero (by norm_num) (pos n x hx).ne')
  have existsB (j : ℕ) : ∃ b : ℝ, 0≤b ∧ (j≤k+1 → ∀ n x, x∈Ω →
      ‖iteratedFDeriv ℝ j (solution (U n) ∘ MovingSection.coords) x‖ ≤ b*(T₀ n)^j*h n) := by
    by_cases cap : j≤k+1
    · obtain ⟨B,bn,bd⟩ := solution_at U T₀ h scale mass tower sm j
        (fun i q z eq => mixed i q z (eq.le.trans cap)) hr
      exact ⟨B,bn,fun _ => bd⟩
    · exact ⟨0,le_rfl,fun jh => False.elim (cap jh)⟩
  choose B bn b using existsB
  let V := fun l => B l+B (l+1)+D l
  have vn (l : ℕ) : 0≤V l := add_nonneg (add_nonneg (bn _) (bn _)) (dn _)
  have slotBound (l : ℕ) (lk : l≤k) (n : ι) (r : Six) (x : T) (hx : x∈Ω) :
      ActualReconstructionBounds.jet l (slot (solution (U n)) (H n) r) x ≤ V l*(T₀ n)^(l+1)*h n := by
    have nn := zero_le_one.trans (scale n)
    have hxreg := (reg n).contDiffAt (op.mem_nhds hx)
    cases r with
    | inl i =>
      apply (slot_left _ _ i l x (hxreg.of_le (WithTop.coe_le_coe.mpr le_top))).trans
      apply (b l (by omega) n x hx).trans
      apply mul_le_mul_of_nonneg_right _ (mass n)
      exact mul_le_mul (by dsimp [V]; linarith [bn (l+1),dn l])
        (pow_le_pow_right₀ (scale n) (Nat.le_succ l)) (pow_nonneg nn _) (vn l)
    | inr i =>
      apply (slot_right _ _ i l x (hxreg.of_le (WithTop.coe_le_coe.mpr le_top))
        (((hH n i).contDiffAt (op.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))).trans
      apply (add_le_add (b (l+1) (by omega) n x hx) (input l lk n i x hx)).trans
      have ub : 0≤B l*(T₀ n)^(l+1)*h n := mul_nonneg (mul_nonneg (bn _) (pow_nonneg nn _)) (mass n)
      dsimp [V]; linarith only [ub]
  let coef := fun l => (k.choose l : ℝ)*C l*V (k-l)
  refine ⟨∑ _r : Six, ∑ l ∈ Finset.range (k+1),coef l,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cn _)) (vn _),?_⟩
  intro n q x hx
  have mreg := coefficient_smooth op (hsu n) (hsv n) (hsw n) (good n) q
  have ureg := slot_smooth op (reg n) (hH n)
  apply (correction_leibniz (s n) (u n) (v n) (w n) (solution (U n)) (H n) q k op mreg ureg x hx).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum; intro r _
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum; intro l hl
  have lk := Finset.mem_range.mp hl
  have nn := zero_le_one.trans (scale n)
  have est := mul_le_mul (mul_le_mul_of_nonneg_left (coeff l (by omega) n q r x hx) (Nat.cast_nonneg (k.choose l)))
    (slotBound (k-l) (by omega) n r x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (cn _) (pow_nonneg nn _)))
  apply est.trans_eq
  dsimp only [coef]
  rw [show k+a+1 = (l+a)+(k-l+1) by omega,pow_add]
  ring

theorem corrections_at {ι : Type*} (U : ι → Comps → Family 0 1) (T₀ h : ι → ℝ)
    (scale : ∀ n, 1≤T₀ n) (mass : ∀ n, 0≤h n)
    (tower : ∀ n i, Tower (U n i)) (sm : ∀ n i, smooth zero_le_one ∞ (U n i))
    (k : ℕ) (mixed : ∀ i q (s : Word), q+s.length≤k+1 → Bound T₀ h 0 1 (q+s.length)
      (fun n x => DifferentiatedGalerkinMixedEquation.jet zero_le_one x q (U n i s)))
    {R : ℝ} (hr : R≤1/6) (s : ℝ) (u : ι→T→T) (v : ι→T→N) (w : ι→T→ℝ) (e : ι→T→J3)
    (hsu : ∀ n, ContDiffOn ℝ ∞ (u n) (Metric.ball 0 R))
    (hsv : ∀ n, ContDiffOn ℝ ∞ (v n) (Metric.ball 0 R))
    (hsw : ∀ n, ContDiffOn ℝ ∞ (w n) (Metric.ball 0 R))
    (hse : ∀ n i, ContDiffOn ℝ ∞ (fun x => e n x i i) (Metric.ball 0 R))
    (pos : ∀ n x, x∈Metric.ball 0 R → 0<1+s*w n x)
    (good : ∀ n x, x∈Metric.ball 0 R → 2 < (pivot (actualJet s (u n) (v n) x)).det)
    (a : ℕ) (C D : ℕ→ℝ) (cn : ∀ k,0≤C k) (dn : ∀ k,0≤D k)
    (coeff : ∀ j, j≤k → ∀ n q r x, x∈Metric.ball 0 R →
      ActualReconstructionBounds.jet j (coefficient s (u n) (v n) (w n) q r) x ≤ C j*(T₀ n)^(j+a))
    (input : ∀ j, j≤k → ∀ n i x, x∈Metric.ball 0 R →
      ActualReconstructionBounds.jet j (fun y => PhysicalRightInverse.datum s (w n) (e n) y i i) x ≤ D j*(T₀ n)^(j+1)*h n)
     :
    ∃ B : ℝ, 0≤B ∧ ∀ n q x, x∈Metric.ball 0 R →
      ActualReconstructionBounds.jet k (correction s (u n) (v n) (w n) (solution (U n)) (PhysicalRightInverse.datum s (w n) (e n)) q) x
        ≤ B*(T₀ n)^(k+a+1)*h n := by
  apply corrections_vary U T₀ h scale mass tower sm k mixed hr (fun _ => s) u v w e hsu hsv hsw hse _ _ a C D cn dn _ _
  all_goals dsimp only
  all_goals assumption


#print axioms corrections_at
end
end Schlafli.DifferentiatedGalerkinReconstructionFinite

