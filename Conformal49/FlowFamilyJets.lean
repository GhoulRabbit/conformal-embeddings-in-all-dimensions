import Conformal49.FlowSegmentEquation
import Conformal49.PicardFieldJets
import Conformal49.GuardedContraction

/-! Uniform joint time and initial-point derivatives of the actual flow on
the entire prescribed strip, for every member of the family of velocity
fields with common finite derivative bounds. -/
namespace Conformal49.FlowFamilyJets
open Set Filter UniformFlow TimeIntegration VolterraSegments PhysicalJetBounds
open scoped Topology ContDiff NNReal
noncomputable section
set_option maxHeartbeats 850000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [ProperSpace E] [FiniteDimensional ℝ E]

theorem on_strip_guarded (d n : ℕ) (T Y M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (P : ℝ), 1 ≤ P → ∀ (f : E → E), ContDiff ℝ ∞ f →
    (∀ k ≤ max 1 n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M*P^(k-(d+1))) →
    ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) →
    ∀ (U : Set E), IsOpen U → domain T U ⊆ strip K → (∀ y ∈ U, ‖y‖ ≤ Y) →
    ∀ a : Family f K, ∀ k ≤ n, ∀ x ∈ domain T U,
      ‖iteratedFDeriv ℝ k a.flow x‖ ≤ C*P^(k-(d+1)) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ E).prod ((constantPath (E := E)).comp (ContinuousLinearMap.snd ℝ ℝ E))
  let J := (ContinuousMap.evalCLM ℝ (M := E) oneTime).comp (ContinuousLinearMap.snd ℝ ℝ (Paths E))
  choose A an uniform using fun k => PicardFieldJets.bounded_linear (E := E) k T
  let S := ∑ k ∈ Finset.range (max 1 n+1), A k
  let B := max 1 (max (S*M) (max ‖L‖ (max |T| (Y + |T| * M))))
  have b1 : 1 ≤ B := le_max_left ..
  have aB : S*M ≤ B := (le_max_left ..).trans (le_max_right ..)
  have lB : ‖L‖ ≤ B := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have sB : max |T| (Y + |T| * M) ≤ B := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  obtain ⟨D,d1,graph⟩ := GuardedContraction.graph (X := ℝ × E) (P := ℝ) (Y := Paths E) d n B b1
  let C := max 1 (‖J‖*D)
  refine ⟨C,le_max_left ..,?_⟩
  intro P p1 f sf jf K k0 lip U uo sub space a
  have pn := zero_le_one.trans p1
  let V := Ioo (-T) T ×ˢ (univ : Set (Paths E))
  let drift := PicardFieldJets.drift f sf.continuous
  let g (z : ℝ × E) := (z.1,samples a.flow z)
  have opn : IsOpen (domain T U) := isOpen_Ioo.prod uo
  have sa := a.smooth.mono sub
  have sg : ContDiffOn ℝ ∞ g (domain T U) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E)).contDiffOn.prodMk (samples_smooth uo sa)
  have maps : MapsTo g (domain T U) V := fun z hz => ⟨hz.1,mem_univ _⟩
  have ids : EqOn (SmoothContraction.residual drift ∘ g) L (domain T U) := by
    intro z hz
    refine Prod.ext ?_ ?_
    · rfl
    change samples a.flow z - z.1 • PathFlow.integralVelocity f sf.continuous (samples a.flow z) = constantPath z.2
    exact sub_eq_iff_eq_add.mpr (FlowSegmentEquation.path_identity sf.continuous a sub hz)
  have speed (x : E) : ‖f x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero,Nat.zero_sub,pow_zero,mul_one] using jf 0 (Nat.zero_le _) x
  have size (x : ℝ × E) (hx : x ∈ domain T U) : ‖g x‖ ≤ B := by
    change max |x.1| ‖samples a.flow x‖ ≤ B
    exact (max_le_max ((abs_lt.mpr hx.1).le.trans (le_abs_self _))
      (FlowSegmentEquation.path_size a sub mn speed space hx)).trans sB
  have smoothDrift := PicardFieldJets.smooth sf
  have ja (i : ℕ) (hi : i ≤ max 1 n) (z : ℝ × Paths E) (hz : z ∈ V) :
      ‖iteratedFDeriv ℝ i drift z‖ ≤ B*P^(i-(d+1)) := by
    have scaled : JetsOn univ f i (M*P^(i-(d+1))) := by
      intro k hk x _
      exact (jf k (hk.trans hi) x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ p1 (Nat.sub_le_sub_right hk _)) mn)
    have e := uniform i f sf _ (mul_nonneg mn (pow_nonneg pn _)) scaled i le_rfl z hz
    have ai : A i ≤ S := Finset.single_le_sum (fun k _ => an k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    apply e.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ai mn).trans aB) (pow_nonneg pn _)
  have jg := graph P p1 (domain T U) V opn (isOpen_Ioo.prod isOpen_univ) drift g L
    smoothDrift.contDiffOn sg maps ids lB size
    (fun x hx => PicardFieldJets.contraction sf.continuous k0 lip (sub hx))
    (fun x hx i hi => ja i hi (g x) (maps hx))
  have same : EqOn (J ∘ g) a.flow (domain T U) := by
    intro x hx
    change samples a.flow x oneTime = a.flow x
    rw [samples_apply sa.continuousOn hx]
    change a.flow ((1:ℝ)*x.1,x.2) = a.flow x
    rw [one_mul]
  intro k hk x hx
  have eqn := same.iteratedFDerivWithin (𝕜 := ℝ) k hx
  simp only [iteratedFDerivWithin_of_isOpen _ opn hx] at eqn
  rw [← eqn]
  rw [J.iteratedFDeriv_comp_left (sg.contDiffAt (opn.mem_nhds hx)) (WithTop.coe_le_coe.mpr le_top)]
  apply (J.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_mul_of_nonneg_left (jg k hk x hx) (norm_nonneg J)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg pn _)

theorem on_strip (n : ℕ) (T Y M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (f : E → E), ContDiff ℝ ∞ f → JetsOn univ f (max 1 n) M →
    ∀ K : ℝ, 0 ≤ K → (∀ x y, ‖f x-f y‖ ≤ K*‖x-y‖) →
    ∀ (U : Set E), IsOpen U → domain T U ⊆ strip K → (∀ y ∈ U, ‖y‖ ≤ Y) →
    ∀ a : Family f K, JetsOn (domain T U) a.flow n C := by
  obtain ⟨C,c1,work⟩ := on_strip_guarded (E := E) 0 n T Y M mn
  refine ⟨C,c1,?_⟩
  intro f sf jf K kn lip U uo sub size a
  have jet (k : ℕ) (hk : k ≤ max 1 n) (x : E) : ‖iteratedFDeriv ℝ k f x‖ ≤ M*(1:ℝ)^(k-(0+1)) := by
    simpa only [one_pow,mul_one] using jf k hk x (mem_univ _)
  intro k hk x hx
  simpa only [one_pow,mul_one] using work 1 le_rfl f sf jet K kn lip U uo sub size a k hk x hx

end
end Conformal49.FlowFamilyJets
