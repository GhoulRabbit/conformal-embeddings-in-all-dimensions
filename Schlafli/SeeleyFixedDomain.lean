import Schlafli.SeeleyPhysicalBox

namespace Schlafli.SeeleyNewtonTorus
open Set MeasureTheory Filter Function SeeleyCube NewtonTorusSmoothing NewtonFourierTail PeriodicTameLimit
open scoped Topology ContDiff ENNReal
noncomputable section

theorem cubeCompact : IsCompact domain := by
  have d : domain = Icc (fun _ : Fin 3 => -(1:ℝ)/128) (fun _ => (1:ℝ)/128) := by
    ext x; constructor
    · exact fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩
    · exact fun h i => ⟨h.1 i,h.2 i⟩
  rw [d]; exact isCompact_Icc

private theorem deriv_germ (f g : P → ℂ) (x : P) (h : f =ᶠ[𝓝 x] g) (i : Fin 3) (k : ℕ) :
    derivative f i k x = derivative g i k x := by
  have q := (continuous_const.update i continuous_id : Continuous (fun t => update x i t)).continuousAt (x:=x i)
  change Tendsto (fun t => update x i t) (𝓝 (x i)) (𝓝 (update x i (x i))) at q
  rw [update_eq_self] at q
  exact (h.comp_tendsto q).iteratedDeriv_eq k

theorem physicalGrade_germ (f g : P → ℂ) (h : ∀ x∈domain, f =ᶠ[𝓝 x] g) (k : ℕ) :
    physicalGrade f k = physicalGrade g k := by
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _
  apply lintegral_congr_ae; apply (ae_restrict_iff' cubeCompact.isClosed.measurableSet).mpr
  exact Eventually.of_forall (fun x hx => by simp only [deriv_germ f g x (h x hx) i l])

theorem compactGradeFinite (f : P → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    physicalGrade f k < ⊤ := by
  apply ENNReal.sum_lt_top.mpr; intro i _; apply ENNReal.sum_lt_top.mpr; intro l _
  obtain ⟨a⟩ := smoothPure f hf hc i
  obtain ⟨A,b⟩ := a.bounded l
  calc
    _ ≤ ∫⁻ _ : P in domain, (ENNReal.ofReal A)^2 := by
      apply lintegral_mono; intro x
      change ‖derivative f i l x‖ₑ^2 ≤ (ENNReal.ofReal A)^2
      rw [pure_deriv f i a l x,←ofReal_norm_eq_enorm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (b x)) _
    _ < ⊤ := by
      rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) cubeCompact.measure_lt_top

theorem fixedDataEnergy (k : ℕ) : ∃ C : ℝ≥0∞, C<⊤ ∧ ∀ (v : ConcreteNewtonStage.Data) (i j : Fin 3),
    ContDiffOn ℝ ∞ (v i j) solveBall →
    let f := fun x => (v i j x : ℂ)
    physicalGrade f k < ⊤ ∧ ENNReal.ofReal (en k (coeff (extendData v i j))) ≤ C * physicalGrade f k := by
  obtain ⟨C,hC,bound⟩ := physicalFourier k
  refine ⟨C,hC,fun v i j h => ?_⟩
  obtain ⟨g,hg,cg,q⟩ := smoothRepresentativeGerm _ h
  let G := fun x => (g x : ℂ)
  have hs : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have hcomp : HasCompactSupport G := cg.comp_left Complex.ofReal_zero
  have eq := physicalGrade_germ (fun x => (v i j x : ℂ)) G (fun x hx =>
    (q x hx).mono (fun y hy => congrArg Complex.ofReal hy)) k
  dsimp only
  rw [eq,extendData_eq v i j g hg (fun x hx => (q x hx).eq_of_nhds)]
  exact ⟨compactGradeFinite G hs hcomp k,bound G hs hcomp⟩

def physicalNorm (f : P → ℂ) (k : ℕ) := Real.sqrt (physicalGrade f k).toReal

/-- Same fixed extension for all grades and all Newton residuals. The
source norm contains only the derivatives of the given input on the
actual closed solving cube of radius 1/128, with ordinary Lebesgue
measure. The 1/100 neighborhood certifies differentiability only. -/
theorem fixedDataNorm (k : ℕ) : ∃ K : ℝ, 0≤K ∧ ∀ (v : ConcreteNewtonStage.Data) (i j : Fin 3),
    ContDiffOn ℝ ∞ (v i j) solveBall →
      normAt k (extendData v i j) ≤ K * physicalNorm (fun x => (v i j x : ℂ)) k := by
  obtain ⟨C,hC,bd⟩ := fixedDataEnergy k
  refine ⟨Real.sqrt C.toReal,Real.sqrt_nonneg _,fun v i j h => ?_⟩
  obtain ⟨finite,le⟩ := bd v i j h
  have w := ENNReal.toReal_mono (ENNReal.mul_lt_top hC finite).ne le
  have nn : 0 ≤ en k (coeff (extendData v i j)) := tsum_nonneg fun _ => sq_nonneg _
  rw [ENNReal.toReal_ofReal nn, ENNReal.toReal_mul] at w
  simpa only [normAt,sob,physicalNorm,Real.sqrt_mul ENNReal.toReal_nonneg] using Real.sqrt_le_sqrt w

#print axioms fixedDataNorm
end
end Schlafli.SeeleyNewtonTorus
