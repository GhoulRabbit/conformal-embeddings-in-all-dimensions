import Schlafli.SmoothGalerkinLimitPhysical
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Schlafli.SmoothGalerkinLimitRegularity
open Set UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit
open scoped Topology
noncomputable section

private def unitWave (r : ℝ) : ℂ := fourier (1:ℤ) (r:UnitAddCircle)
private def ω : ℂ := 2*Real.pi*Complex.I
private theorem has_wave (r : ℝ) : HasDerivAt unitWave (ω*unitWave r) r := by
  unfold unitWave ω
  simpa only [Int.cast_one,Complex.ofReal_one,mul_one,div_one] using hasDerivAt_fourier (1:ℝ) (1:ℤ) r

private theorem unit_smooth (m : ℕ∞) : ContDiff ℝ m unitWave := by
  unfold unitWave
  simp only [fourier_coe_apply]
  simp only [Int.cast_one,Complex.ofReal_one,mul_one,div_one]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem derivative (s : ℕ) : iteratedDeriv s unitWave = fun r => ω^s*unitWave r := by
  induction s with
  | zero => funext r; simp
  | succ s ih =>
    rw [iteratedDeriv_succ,ih]; funext r
    rw [((has_wave r).const_mul (ω^s)).deriv,pow_succ]; ring

private def plane (k : Mode) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (k 0:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (k 1:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem plane_bound (k : Mode) : ‖plane k‖ ≤ 2*growth k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith [growth_pos k])
  intro x
  change ‖(k 0:ℝ)*x.1+(k 1:ℝ)*x.2‖ ≤ _
  have f (j : Fin 2) : |(k j:ℝ)| ≤ growth k := by
    unfold growth; rw [←Int.cast_abs,←Int.cast_natAbs]
    fin_cases j
    · exact (Nat.cast_le.mpr (le_max_left (k 0).natAbs (k 1).natAbs)).trans (by linarith)
    · exact (Nat.cast_le.mpr (le_max_right (k 0).natAbs (k 1).natAbs)).trans (by linarith)
  have a := mul_le_mul (f 0) (norm_fst_le x) (norm_nonneg _) (growth_pos _).le
  have b := mul_le_mul (f 1) (norm_snd_le x) (norm_nonneg _) (growth_pos _).le
  refine (norm_add_le _ _).trans ?_; rw [norm_mul,norm_mul,Real.norm_eq_abs (k 0:ℝ),Real.norm_eq_abs (k 1:ℝ)]
  linarith only [a,b]

private theorem represent (k : Mode) (p : ℝ×ℝ) :
    mFourier k (point p.1 p.2) = unitWave (plane k p) := by
  change (∏ j, fourier (k j) (point p.1 p.2 j))=_
  rw [Fin.prod_univ_two]
  change fourier (k 0) (p.1:UnitAddCircle) * fourier (k 1) (p.2:UnitAddCircle) =
    fourier (1:ℤ) (((k 0:ℝ)*p.1+(k 1:ℝ)*p.2:ℝ):UnitAddCircle)
  simp only [fourier_coe_apply,←Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_intCast,
    Int.cast_one,Complex.ofReal_one,div_one,mul_one]; congr 1; ring

private theorem plane_deriv (s : ℕ) (k : Mode) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ s (unitWave ∘ plane k) x‖ ≤ (‖ω‖*2)^s*growth k^s := by
  rw [(plane k).iteratedFDeriv_comp_right (unit_smooth s) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,derivative]
  have un : ‖unitWave (plane k x)‖=1 := Circle.norm_coe _
  simp only [norm_mul,norm_pow,un,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (plane_bound k) s) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  ring

/-- Rapidly decaying amplitudes on the closed time interval reconstruct
genuinely smooth fields in the two original real space variables. -/
theorem space_smooth {a b : ℝ} (z : Mode → Trace a b)
    (rapid : ∀ s : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖z k‖*growth k^s ≤ R) (t : Time a b) :
    ContDiff ℝ Order (fun x : ℝ×ℝ => field z (fun _ => 1) (t,point x.1 x.2)) := by
  choose R pos high using rapid
  let F (k : Mode) : ℝ×ℝ → ℂ := (z k t) • (unitWave ∘ plane k)
  let v (s : ℕ) (k : Mode) := ((‖ω‖*2)^s*R (s+3))*((growth k)^3)⁻¹
  have d (s : ℕ) (k : Mode) (x : ℝ×ℝ) : ‖iteratedFDeriv ℝ s (F k) x‖ ≤ v s k := by
    have h := (unit_smooth s).comp (plane k).contDiff
    rw [show F k = (z k t) • (unitWave ∘ plane k) by rfl,iteratedFDeriv_const_smul_apply h.contDiffAt,norm_smul (z k t) (iteratedFDeriv ℝ s (unitWave ∘ plane k) x)]
    refine (mul_le_mul ((z k).norm_coe_le_norm _) (plane_deriv s k x) (norm_nonneg _) (norm_nonneg _)).trans ?_
    unfold v; rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (growth_pos _) _)]
    have hh := mul_le_mul_of_nonneg_left (high (s+3) k) (pow_nonneg (mul_nonneg (norm_nonneg ω) (by norm_num : (0:ℝ)≤2)) s)
    rw [pow_add] at hh; nlinarith only [hh]
  have hs := contDiff_tsum (N:=(⊤:ℕ∞)) (f:=F)
    (fun k => ((unit_smooth ⊤).comp (plane k).contDiff).const_smul (z k t))
    (fun s _ => growth_summable.mul_left ((‖ω‖*2)^s*R (s+3))) (fun s k x _ => d s k x)
  have toSlab : Summable fun k => (1:ℂ) • waveTrace k (z k) := by
    apply (growth_summable.mul_left (R 3)).of_norm_bounded
    intro k
    rw [one_smul,←div_eq_mul_inv,le_div_iff₀ (pow_pos (growth_pos _) _)]
    refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (growth_pos _).le _)).trans (high 3 k)
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y; change ‖z k y.1*mFourier k y.2‖ ≤ ‖z k‖
    rw [norm_mul]
    exact (mul_le_mul ((z k).norm_coe_le_norm _) (((mFourier k).norm_coe_le_norm _).trans_eq (mFourier_norm (n:=k)))
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  convert hs using 1
  funext x
  symm
  have hh := (ContinuousMap.evalCLM ℂ (t,point x.1 x.2) : Slab a b →L[ℂ] ℂ).map_tsum toSlab
  change (∑' k, F k x) = _
  rw [show field z (fun _ => 1) (t,point x.1 x.2) = ∑' k, (1:ℂ) • waveTrace k (z k) (t,point x.1 x.2) from hh]
  apply tsum_congr; intro k
  simp only [one_smul]; change z k t*unitWave (plane k x) = z k t*mFourier k (point x.1 x.2)
  rw [represent k x]

#print axioms space_smooth
end
end Schlafli.SmoothGalerkinLimitRegularity