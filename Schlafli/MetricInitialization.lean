import Schlafli.ShrinkingGerm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Schlafli.MetricInitialization
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

abbrev V3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Smooth := ((⊤ : ℕ∞) : WithTop ℕ∞)

def target (g : V3 → Mat3) (s r : ℝ) (i j : Fin 3) (x : V3) : ℝ :=
  (g (r • x) i j - (1 : Mat3) i j) / s

/-- All nine actual entries of the rescaled target have small jets on the
same fixed compact set and for the same scale. -/
theorem small_metric_jets {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (s : ℝ) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ i j x, x ∈ K → r • x ∈ Ω ∧
      ∀ d ≤ k, ‖iteratedFDeriv ℝ d (target g s r i j) x‖ < ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  exact ShrinkingGerm.small_finite_jet ho hz hk
    (f := fun x => (g x i j - (1:Mat3) i j) / s) (by simp [g0])
    (((hg i j).sub contDiffOn_const).div_const s) k he

private theorem jet_continuous {Ω K : Set V3} (ho : IsOpen Ω)
    {g : V3 → Mat3} (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (s r : ℝ)
    (hstay : ∀ x ∈ K, r • x ∈ Ω) (i j : Fin 3) (d : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ d (target g s r i j)) K := by
  let A := (fun x : V3 => r • x) ⁻¹' Ω
  have ha : IsOpen A := ho.preimage (continuous_const_smul r)
  have hsub : K ⊆ A := hstay
  have smooth : ContDiffOn ℝ Smooth (target g s r i j) A :=
    (((hg i j).sub contDiffOn_const).div_const s).comp
      (contDiff_const_smul r).contDiffOn (fun _ hx => hx)
  have hi : (d : WithTop ℕ∞) ≤ Smooth := by
    unfold Smooth
    exact_mod_cast (le_of_lt (ENat.coe_lt_top d))
  have cont := smooth.continuousOn_iteratedFDerivWithin hi ha.uniqueDiffOn
  have ordinary : ContinuousOn (iteratedFDeriv ℝ d (target g s r i j)) A :=
    cont.congr (fun x hx => (iteratedFDerivWithin_of_isOpen d ha hx).symm)
  exact ordinary.mono hsub

/-- The integral here is an ordinary Bochner integral, with integrability
proved using continuity on the compact domain. -/
theorem derivative_energy_tendsTo_zero {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (i j : Fin 3) (d : ℕ) :
    Tendsto (fun r : ℝ => ∫ x in K, ‖iteratedFDeriv ℝ d (target g s r i j) x‖^2 ∂μ)
      (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let m := μ.real K
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have den : 0 < m+1 := by linarith
  let δ := Real.sqrt (ε/(m+1))
  have hd : 0 < δ := Real.sqrt_pos.2 (div_pos he den)
  have hsq : δ^2 = ε/(m+1) := Real.sq_sqrt (div_pos he den).le
  filter_upwards [small_metric_jets ho hz hk g0 hg s d hd] with r hr
  have hf := ((jet_continuous ho hg s r (fun x hx => (hr i j x hx).1) i j d).norm.pow 2
    ).integrableOn_compact (μ := μ) hk
  have hc : IntegrableOn (fun _ : V3 => δ^2) K μ :=
    continuousOn_const.integrableOn_compact hk
  have bound := setIntegral_mono_on hf hc hk.measurableSet (fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) ((hr i j x hx).2 d le_rfl).le 2)
  rw [setIntegral_const, smul_eq_mul] at bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  apply lt_of_le_of_lt bound
  change m*δ^2 < ε
  calc m*δ^2 < (m+1)*δ^2 := mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hd)
       _ = ε := by rw [hsq]; field_simp

def totalEnergy (μ : Measure V3) (K : Set V3) (k : ℕ) (g : V3 → Mat3) (s r : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ d ∈ Finset.range (k+1),
    ∫ x in K, ‖iteratedFDeriv ℝ d (target g s r i j) x‖^2 ∂μ

theorem total_energy_tendsTo_zero {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (k : ℕ) :
    Tendsto (totalEnergy μ K k g s) (𝓝 0) (𝓝 0) := by
  simpa [totalEnergy] using
    (tendsto_finset_sum Finset.univ fun (i : Fin 3) _ =>
      tendsto_finset_sum Finset.univ fun (j : Fin 3) _ =>
        tendsto_finset_sum (Finset.range (k+1)) fun d _ =>
          derivative_energy_tendsTo_zero ho hz hk g0 hg μ s i j d)

def jetL2Norm (μ : Measure V3) (K : Set V3) (k : ℕ) (g : V3 → Mat3) (s r : ℝ) :=
  Real.sqrt (totalEnergy μ K k g s r)

theorem jetL2Norm_tendsTo_zero {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (k : ℕ) :
    Tendsto (jetL2Norm μ K k g s) (𝓝 0) (𝓝 0) := by
  simpa [jetL2Norm, Function.comp_def] using
    ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
      (total_energy_tendsTo_zero ho hz hk g0 hg μ s k))

/-- The two thresholds are independent, as required for the small residual
and bounded higher norm after the reference parameter s has been fixed. -/
theorem exists_common_scale {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (low high : ℕ)
    {ε η rmax : ℝ} (he : 0 < ε) (heta : 0 < η) (hrmax : 0 < rmax) :
    ∃ r : ℝ, 0 < r ∧ r < rmax ∧ (∀ x ∈ K, r • x ∈ Ω) ∧
      jetL2Norm μ K low g s r < ε ∧ jetL2Norm μ K high g s r < η := by
  have hlow := (jetL2Norm_tendsTo_zero ho hz hk g0 hg μ s low).eventually
    (Iio_mem_nhds he)
  have hhigh := (jetL2Norm_tendsTo_zero ho hz hk g0 hg μ s high).eventually
    (Iio_mem_nhds heta)
  have stays := small_metric_jets ho hz hk g0 hg s 0 zero_lt_one
  have h : ∀ᶠ r : ℝ in 𝓝 0, r < rmax ∧ (∀ x ∈ K, r • x ∈ Ω) ∧
      jetL2Norm μ K low g s r < ε ∧ jetL2Norm μ K high g s r < η := by
    filter_upwards [hlow, hhigh, stays, Iio_mem_nhds hrmax] with r h1 h2 h3 h4
    exact ⟨h4, fun x hx => (h3 0 0 x hx).1, h1, h2⟩
  obtain ⟨r, hr, hp⟩ := ((h.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  exact ⟨r, hp, hr⟩

def coordinateEnergy (μ : Measure V3) (K : Set V3) (d : ℕ)
    (word : Fin d → Fin 3) (g : V3 → Mat3) (s : ℝ) (i j : Fin 3) (r : ℝ) : ℝ :=
  ∫ x in K, ‖iteratedFDeriv ℝ d (target g s r i j) x
    (fun a => Pi.single (word a) (1:ℝ))‖^2 ∂μ

theorem coordinate_energy_tendsTo_zero {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (i j : Fin 3) (d : ℕ)
    (word : Fin d → Fin 3) : Tendsto (coordinateEnergy μ K d word g s i j) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (derivative_energy_tendsTo_zero ho hz hk g0 hg μ s i j d)
  · exact Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)
  filter_upwards [small_metric_jets ho hz hk g0 hg s 0 zero_lt_one] with r hr
  let v : Fin d → V3 := fun a => Pi.single (word a) (1:ℝ)
  let A := iteratedFDeriv ℝ d (target g s r i j)
  have hc : ContinuousOn A K := jet_continuous ho hg s r (fun x hx => (hr i j x hx).1) i j d
  have hev : ContinuousOn (fun x => A x v) K := (continuous_eval_const v).comp_continuousOn hc
  apply setIntegral_mono_on (hev.norm.pow 2 |>.integrableOn_compact hk)
    (hc.norm.pow 2 |>.integrableOn_compact hk) hk.measurableSet
  intro x _
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [v, Pi.norm_single] using (A x).le_opNorm v

/-- The coordinate Sobolev square sum uses every ordered word of coordinate
directions. Each mixed partial of order at most k occurs, with multiplicity. -/
def coordinateSobolev (μ : Measure V3) (K : Set V3) (k : ℕ) (g : V3 → Mat3)
    (s r : ℝ) : ℝ := Real.sqrt
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ d ∈ Finset.range (k+1),
    ∑ word : Fin d → Fin 3, coordinateEnergy μ K d word g s i j r)

theorem coordinateSobolev_tendsTo_zero {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (k : ℕ) :
    Tendsto (coordinateSobolev μ K k g s) (𝓝 0) (𝓝 0) := by
  have tend := (tendsto_finset_sum Finset.univ fun (i : Fin 3) _ =>
      tendsto_finset_sum Finset.univ fun (j : Fin 3) _ =>
        tendsto_finset_sum (Finset.range (k+1)) fun d _ =>
          tendsto_finset_sum Finset.univ fun word _ =>
            coordinate_energy_tendsTo_zero ho hz hk g0 hg μ s i j d word)
  simpa [coordinateSobolev, Function.comp_def] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp tend)

theorem exists_coordinate_scale {Ω K : Set V3} (ho : IsOpen Ω) (hz : (0:V3) ∈ Ω)
    (hk : IsCompact K) {g : V3 → Mat3} (g0 : g 0 = 1)
    (hg : ∀ i j, ContDiffOn ℝ Smooth (fun x => g x i j) Ω)
    (μ : Measure V3) [IsLocallyFiniteMeasure μ] (s : ℝ) (low high : ℕ)
    {ε η rmax : ℝ} (he : 0 < ε) (heta : 0 < η) (hrmax : 0 < rmax) :
    ∃ r : ℝ, 0 < r ∧ r < rmax ∧ (∀ x ∈ K, r • x ∈ Ω) ∧
      coordinateSobolev μ K low g s r < ε ∧ coordinateSobolev μ K high g s r < η := by
  have hlow := (coordinateSobolev_tendsTo_zero ho hz hk g0 hg μ s low).eventually (Iio_mem_nhds he)
  have hhigh := (coordinateSobolev_tendsTo_zero ho hz hk g0 hg μ s high).eventually (Iio_mem_nhds heta)
  have stays := small_metric_jets ho hz hk g0 hg s 0 zero_lt_one
  have h : ∀ᶠ r : ℝ in 𝓝 0, r < rmax ∧ (∀ x ∈ K, r • x ∈ Ω) ∧
      coordinateSobolev μ K low g s r < ε ∧ coordinateSobolev μ K high g s r < η := by
    filter_upwards [hlow, hhigh, stays, Iio_mem_nhds hrmax] with r h1 h2 h3 h4
    exact ⟨h4, fun x hx => (h3 0 0 x hx).1, h1, h2⟩
  obtain ⟨r, hr, hp⟩ := ((h.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  exact ⟨r, hp, hr⟩

#print axioms small_metric_jets
#print axioms derivative_energy_tendsTo_zero
#print axioms total_energy_tendsTo_zero
#print axioms exists_common_scale
#print axioms exists_coordinate_scale
end
end Schlafli.MetricInitialization
