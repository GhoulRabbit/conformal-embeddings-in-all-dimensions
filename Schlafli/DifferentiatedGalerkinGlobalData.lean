import Schlafli.DifferentiatedGalerkinRawStages
import Schlafli.GlobalPeriodicBounds

namespace Schlafli.DifferentiatedGalerkinGlobalData
open Set Filter PhysicalGalerkin GlobalPeriodicBounds DifferentiatedGalerkinData SpatialJetCalculus
open SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitJets SmoothGalerkinLimitDataJets
open DifferentiatedGalerkinMixedGrowth DifferentiatedGalerkinMixedEquation SpatialJetGradient
open scoped Topology ContDiff
noncomputable section

theorem tower_unique {a b : ℝ} {U V : Family a b} (hu : Tower U) (hv : Tower V) (h : U []=V []) :
    ∀ s, U s=V s := by
  intro s
  induction s with
  | nil => exact h
  | cons j s ih =>
    ext ⟨t,x⟩
    have u := hu j s t x 0
    have v := hv j s t x 0
    rw [ih] at u
    simpa [shift] using u.unique v

theorem native_words {a b : ℝ} (ab : a≤b) (D : Datum) (s : Word) :
    raw (slab D a b) s=GlobalPeriodicInput.family a b D.val D.smooth s := by
  obtain ⟨base,tower,_⟩ := PhysicalInputJetTower.from_physical_field ab (slab D a b) (fun m _ => by
    obtain ⟨C,_,bd⟩ := GlobalPeriodicInput.raw_bounds a b ab D.val D.smooth (m+3)
    refine ⟨C,fun t => ?_⟩
    have h := bd t t.property
    change PureBound (m+3) ((slab D a b).curry (projIcc a b ab t.val)) C at h
    rwa [projIcc_of_mem ab t.property] at h) (GlobalPeriodicInput.regular a b ab D.val D.smooth [])
  exact tower_unique tower (GlobalPeriodicInput.tower a b D.val D.smooth) base s

def native (D : Datum) (q : ℕ) (s : Word) (x : ℝ×ℝ) (t : ℝ) :=
  iteratedDeriv q (fun r : ℝ => GlobalPeriodicInput.word D.val s (r,dx x)) t

theorem native_eq {a b : ℝ} (ab : a≤b) (D : Datum) (q : ℕ) (s : Word) (x : ℝ×ℝ) (t : ℝ) (ht : t∈Ioo a b) :
    jet ab x q (raw (slab D a b) s) t=native D q s x t := by
  rw [native_words ab]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  change GlobalPeriodicInput.word D.val s ((projIcc a b ab r).val,dx x)= _
  rw [projIcc_of_mem ab ⟨hr.1.le,hr.2.le⟩]

private theorem invUnit : ‖unitI⁻¹‖≤1 := by
  rw [norm_inv,unitI,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_two]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

/-- Unnormalized derivatives on the ordinary periodic cover bound all normalized
torus derivative witnesses, with their exact original derivative order. -/
theorem pure {a b : ℝ} (ab : a≤b) (D : Datum) (m : ℕ) (t : ℝ) (ht : t∈Icc a b) (C : ℝ) (c : 0≤C)
    (base : ∀ x, ‖GlobalPeriodicInput.word D.val [] (t,dx x)‖≤C)
    (high : ∀ j x, ‖GlobalPeriodicInput.word D.val (List.replicate m j) (t,dx x)‖≤C) :
    PureBound m (slice ab (slab D a b) t) C := by
  let U := GlobalPeriodicInput.family a b D.val D.smooth
  have norm (s : Word) (h : ∀ x, ‖GlobalPeriodicInput.word D.val s (t,dx x)‖≤C) : ‖slice ab (U s) t‖≤C := by
    apply (ContinuousMap.norm_le _ c).mpr
    intro y
    obtain ⟨p,e⟩ := GlobalPeriodicInput.open_chart.surjective (t,y)
    have xx : dx p.2=y := congrArg Prod.snd e
    change ‖GlobalPeriodicInput.word D.val s ((projIcc a b ab t).val,y)‖≤C
    rw [projIcc_of_mem ab ht,←xx]; exact h p.2
  refine ⟨norm [] base,fun j => ?_⟩
  let v := fun n : ℕ => (unitI⁻¹)^n • slice ab (U (List.replicate n j)) t
  refine ⟨v,by simp [v,U,slab],?_,?_⟩
  · have ns (z : ℂ) (u : Field) : ‖z • u‖=‖z‖*‖u‖ := norm_smul z u
    rw [show v m=_ from rfl,ns,norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) invUnit) (norm _ (high j)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro k _ x r
    have step := (GlobalPeriodicInput.tower a b D.val D.smooth j (List.replicate k j) (projIcc a b ab t) x r).const_mul ((unitI⁻¹)^k)
    change HasDerivAt (fun w => (unitI⁻¹)^k*(U _ (_,shift j w+x)))
      (unitI*((unitI⁻¹)^(k+1)*(U _ (_,shift j r+x)))) r
    rw [List.replicate_succ]
    convert step using 1
    have nz : unitI≠0 := by dsimp [unitI]; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [pow_succ]; field_simp; dsimp [U]; ring

#print axioms pure
#print axioms native_eq
end
end Schlafli.DifferentiatedGalerkinGlobalData
