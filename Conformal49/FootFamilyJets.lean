import Conformal49.FlowFamilyJets
import Conformal49.AffineObservable
import Conformal49.UniformFoot

/-! Quantitative finite jets of the actual inverse position of a ray.
The starting position is bounded by displacement, and the inverse graph is
controlled by the same contraction margin that defines the original chart. -/
namespace Conformal49.FootFamilyJets
open Set Filter Metric PhysicalJetBounds UniformFoot UniformFlow
open scoped Topology ContDiff NNReal
noncomputable section
set_option maxHeartbeats 900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev AIn (E : Type) := Param E × E

private def input : AIn E →L[ℝ] Param E :=
  let p := ContinuousLinearMap.fst ℝ (Param E) E
  let z := ContinuousLinearMap.snd ℝ ℝ (E × E)
  ((ContinuousLinearMap.fst ℝ ℝ (E × E)).comp p).prod
    ((ContinuousLinearMap.snd ℝ (Param E) E).prod (((ContinuousLinearMap.snd ℝ E E).comp z).comp p))

private def linearPart : AIn E →L[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))).comp
    (ContinuousLinearMap.fst ℝ (Param E) E) + ContinuousLinearMap.snd ℝ (Param E) E

private def observe : (E × E) →L[ℝ] E := -(ContinuousLinearMap.fst ℝ E E)

theorem from_flow_guarded (d n : ℕ) (M : ℝ) (m1 : 1 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : ℝ), 1 ≤ P → ∀ {f : E × E → E × E} {K : ℝ} (a : Family f K) (c : Inverse a) (U : Set (Param E)), IsOpen U →
      U ⊆ domain K → (∀ z ∈ U, max ‖z‖ ‖c.foot z‖ ≤ M) →
      (∀ z ∈ U, ∀ k ≤ max 1 n, ‖iteratedFDeriv ℝ k a.flow (z.1,(c.foot z,z.2.2))‖ ≤ M*P^(k-(d+1))) →
      ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k c.foot x‖ ≤ C*P^(k-(d+1)) := by
  let L := input (E := E)
  let Q := linearPart (E := E)
  let R := observe (E := E)
  let incl := ContinuousLinearMap.inl ℝ (Param E) E
  let out := ContinuousLinearMap.snd ℝ (Param E) E
  choose D dn obs using fun j => AffineObservable.bounds_linear Q L R j
  let S := ∑ j ∈ Finset.range (max 1 n+1), D j
  let B := max M (max (S*M) ‖incl‖)
  have mb : M ≤ B := le_max_left ..
  have db : S*M ≤ B := (le_max_left ..).trans (le_max_right ..)
  have lb : ‖incl‖ ≤ B := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨F,f1,graph⟩ := GuardedContraction.graph (X := Param E) (P := Param E) (Y := E) d n B (m1.trans mb)
  refine ⟨‖out‖*F,mul_nonneg out.opNorm_nonneg (zero_le_one.trans f1),?_⟩
  intro P p1 f K a c U uo sub size jets
  have pn := zero_le_one.trans p1
  let A (w : AIn E) := Q w + R (a.flow (L w))
  let g (z : Param E) := (z,c.foot z)
  let V := L ⁻¹' strip K
  have vo : IsOpen V := (open_strip K).preimage L.continuous
  have sr : ContDiffOn ℝ ∞ (a.flow ∘ L) V := a.smooth.comp L.contDiff.contDiffOn (fun _ h => h)
  have sA : ContDiffOn ℝ ∞ A V := Q.contDiff.contDiffOn.add (R.contDiff.comp_contDiffOn sr)
  have sg : ContDiffOn ℝ ∞ g U := contDiffOn_id.prodMk (c.smooth.mono sub)
  have scope : MapsTo g U V := by
    intro z hz
    change |z.1| * K < 1/2
    exact (show |z.1| * K < 1/4 from sub hz).trans (by norm_num)
  have ids : EqOn (SmoothContraction.residual A ∘ g) incl U := by
    intro z hz
    refine Prod.ext ?_ ?_
    · rfl
    · change c.foot z - ((z.2.1+c.foot z) + -(a.flow (z.1,(c.foot z,z.2.2))).1) = 0
      rw [c.reaches z (sub hz)]
      abel
  have ct (z : Param E) (hz : z ∈ U) : ContractingWith (1/2:ℝ≥0) (fun v => A (z,v)) := by
    refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),LipschitzWith.of_dist_le_mul (fun v y => ?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    have eqn : A (z,v)-A (z,y) = -(offset a z.1 v z.2.2 - offset a z.1 y z.2.2) := by
      change ((z.2.1+v) + -(a.flow (z.1,(v,z.2.2))).1) -
        ((z.2.1+y) + -(a.flow (z.1,(y,z.2.2))).1) =
          -(((a.flow (z.1,(v,z.2.2))).1-v) - ((a.flow (z.1,(y,z.2.2))).1-y))
      abel
    rw [eqn,norm_neg]
    have tm : |z.1| * K < 1/4 := sub hz
    have half : 2*|z.1| * K ≤ 1/2 := by linarith only [tm]
    exact (offset_bound a (sub hz) v y).trans (mul_le_mul_of_nonneg_right (by simpa using half) (norm_nonneg _))
  have cap (z : Param E) (hz : z ∈ U) (k : ℕ) (hk : k ≤ max 1 n) :
      ‖iteratedFDeriv ℝ k A (g z)‖ ≤ B*P^(k-(d+1)) := by
    have ge : 1 ≤ P^(k-(d+1)) := one_le_pow₀ p1
    have mg := le_mul_of_one_le_right (zero_le_one.trans m1) ge
    have lower (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j a.flow (L (g z))‖ ≤ M*P^(k-(d+1)) :=
      (jets z hz j (hj.trans hk)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ p1 (Nat.sub_le_sub_right hj _)) (zero_le_one.trans m1))
    have v := obs k _ (m1.trans mg) _ (open_strip K) a.flow a.smooth (g z) (scope hz)
      ((size z hz).trans mg) lower k le_rfl
    have dk : D k ≤ S := Finset.single_le_sum (fun j _ => dn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    apply v.trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right dk (zero_le_one.trans m1)).trans db) (pow_nonneg pn _)
  have jg := graph P p1 U V uo vo A g incl sA sg scope ids lb (fun z hz => (size z hz).trans mb) ct cap
  intro k hk x hx
  change ‖iteratedFDeriv ℝ k (out ∘ g) x‖ ≤ _
  rw [out.iteratedFDeriv_comp_left (sg.contDiffAt (uo.mem_nhds hx)) (WithTop.coe_le_coe.mpr le_top)]
  exact (out.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (jg k hk x hx) (norm_nonneg out)).trans_eq (mul_assoc ..).symm)

theorem from_flow (n : ℕ) (M : ℝ) (m1 : 1 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {f : E × E → E × E} {K : ℝ} (a : Family f K) (c : Inverse a) (U : Set (Param E)), IsOpen U →
      U ⊆ domain K → (∀ z ∈ U, max ‖z‖ ‖c.foot z‖ ≤ M) →
      (∀ z ∈ U, ∀ k ≤ max 1 n, ‖iteratedFDeriv ℝ k a.flow (z.1,(c.foot z,z.2.2))‖ ≤ M) →
      JetsOn U c.foot n C := by
  obtain ⟨C,cn,solve⟩ := from_flow_guarded (E := E) 0 n M m1
  refine ⟨C,cn,?_⟩
  intro f K a c U uo sub size jets k hk x hx
  simpa only [one_pow,mul_one] using solve 1 le_rfl a c U uo sub size
    (fun z hz j hj => by simpa only [one_pow,mul_one] using jets z hz j hj) k hk x hx

variable [ProperSpace E] [FiniteDimensional ℝ E]

theorem from_field_guarded (d n : ℕ) (T Y M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : ℝ), 1 ≤ P → ∀ (f : E × E → E × E), ContDiff ℝ ∞ f →
    (∀ k ≤ max 1 n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M*P^(k-(d+1))) →
    ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) →
    (∀ t ∈ Ioo (-T) T, |t| * K < 1/4) →
    ∀ (a : Family f K) (c : Inverse a) (U : Set (Param E)), IsOpen U →
      (∀ z ∈ U, z.1 ∈ Ioo (-T) T ∧ ‖z.2‖ ≤ Y) →
      ∀ k ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k c.foot x‖ ≤ C*P^(k-(d+1)) := by
  let Y₁ := max Y (Y + |T| * M) + 1
  obtain ⟨D,d1,bd⟩ := FlowFamilyJets.on_strip_guarded (E := E × E) d (max 1 n) T Y₁ M mn
  let B := max D (max |T| Y₁)
  have dB : D ≤ B := le_max_left ..
  obtain ⟨C,cn,fc⟩ := from_flow_guarded (E := E) d n B (d1.trans dB)
  refine ⟨C,cn,?_⟩
  intro P p1 f sf jf K kn lip clock a c U uo inputs
  have sub : U ⊆ domain K := fun z hz => clock z.1 (inputs z hz).1
  have speed (p : E × E) : ‖f p‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero,Nat.zero_sub,pow_zero,mul_one] using jf 0 (Nat.zero_le _) p
  have reach (z : Param E) (hz : z ∈ U) : ‖c.foot z‖ ≤ Y + |T| * M := by
    have d := c.displacement M mn speed (sub hz)
    have step := norm_sub_norm_le (c.foot z) z.2.1
    rw [norm_sub_rev] at step
    have space := (norm_fst_le z.2).trans (inputs z hz).2
    have clockT := ((abs_lt.mpr (inputs z hz).1).le.trans (le_abs_self _))
    have dp := d.trans (mul_le_mul_of_nonneg_right clockT mn)
    linarith
  have ly : Y < Y₁ := by dsimp only [Y₁]; linarith only [le_max_left Y (Y + |T| * M)]
  have ly' : Y + |T| * M < Y₁ := by dsimp only [Y₁]; linarith only [le_max_right Y (Y + |T| * M)]
  apply fc P p1 a c U uo sub
  · intro z hz
    apply (max_le _ _ : max ‖z‖ ‖c.foot z‖ ≤ max |T| Y₁).trans (le_max_right ..)
    · exact max_le_max ((abs_lt.mpr (inputs z hz).1).le.trans (le_abs_self _)) ((inputs z hz).2.trans ly.le)
    · exact (reach z hz).trans (ly'.le.trans (le_max_right ..))
  · let B₀ := ball (0:E × E) Y₁
    have onTime : VolterraSegments.domain T B₀ ⊆ strip K := fun z hz => (clock z.1 hz.1).trans (by norm_num)
    have cap := bd P p1 f sf (by simpa using jf) K kn lip B₀ isOpen_ball onTime
      (fun z hz => (mem_ball_zero_iff.mp hz).le) a
    intro z hz k hk
    have inside : (c.foot z,z.2.2) ∈ B₀ := mem_ball_zero_iff.mpr (max_lt ((reach z hz).trans_lt ly')
      (((norm_snd_le z.2).trans (inputs z hz).2).trans_lt ly))
    exact (cap k hk (z.1,(c.foot z,z.2.2)) ⟨(inputs z hz).1,inside⟩).trans
      (mul_le_mul_of_nonneg_right dB (pow_nonneg (zero_le_one.trans p1) _))

theorem from_field (n : ℕ) (T Y M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : E × E → E × E), ContDiff ℝ ∞ f → JetsOn univ f (max 1 n) M →
    ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) →
    (∀ t ∈ Ioo (-T) T, |t| * K < 1/4) →
    ∀ (a : Family f K) (c : Inverse a) (U : Set (Param E)), IsOpen U →
      (∀ z ∈ U, z.1 ∈ Ioo (-T) T ∧ ‖z.2‖ ≤ Y) → JetsOn U c.foot n C := by
  obtain ⟨C,cn,solve⟩ := from_field_guarded (E := E) 0 n T Y M mn
  refine ⟨C,cn,?_⟩
  intro f sf jf K kn lip clock a c U uo inputs k hk x hx
  simpa only [one_pow,mul_one] using solve 1 le_rfl f sf
    (fun j hj y => by simpa only [one_pow,mul_one] using jf j hj y (mem_univ _))
    K kn lip clock a c U uo inputs k hk x hx

end
end Conformal49.FootFamilyJets
