import Conformal49.AmplitudeJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Bounds uniform in the positive radial frequency on compact subsets of a
phase chart. Each differentiation of a real oscillatory phase costs at most
one power of the radial frequency. -/
namespace Conformal49.OscillatoryEstimates
open Set Filter
open scoped Topology ContDiff
noncomputable section

def frequency (r : ℝ) : ℂ := (r : ℂ) * Complex.I

def oscillation (r : ℝ) (t : ℝ) := Complex.exp (frequency r * (t : ℂ))

theorem norm_frequency {r : ℝ} (hr : 0 ≤ r) : ‖frequency r‖ = r := by
  simp [frequency,abs_of_nonneg hr]

theorem norm_oscillation (r t : ℝ) : ‖oscillation r t‖ = 1 := by
  rw [oscillation,Complex.norm_exp]
  simp [frequency,Complex.mul_re]

theorem oscillator_jets {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (oscillation r) t‖ = r ^ n := by
  let c := frequency r
  have ds (s : ℝ) : HasDerivAt (oscillation r) (c * oscillation r s) s := by
    have d := (((Complex.hasDerivAt_exp (c*(s:ℂ))).comp (s:ℂ) ((hasDerivAt_id' (s:ℂ)).const_mul c)).comp_ofReal)
    change HasDerivAt (fun t : ℝ => Complex.exp (c*(t:ℂ))) (c * Complex.exp (c*(s:ℂ))) s
    simpa only [mul_one, mul_comm c (Complex.exp _)] using d
  have dn (m : ℕ) : iteratedDeriv m (oscillation r) = fun s => c^m * oscillation r s := by
    induction m with
    | zero => ext s; simp
    | succ m ih =>
      rw [iteratedDeriv_succ,ih]
      funext s
      rw [((ds s).const_mul (c^m)).deriv,pow_succ,mul_assoc]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,dn,norm_mul,norm_pow,norm_oscillation,mul_one,norm_frequency hr]

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U K : Set D}

/-- A common bound for every derivative through order n on a fixed compact set. -/
theorem compact_jets (uo : IsOpen U) (compact : IsCompact K) (sub : K ⊆ U) {f : D → F}
    (sm : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDeriv ℝ i f z‖ ≤ M := by
  classical
  have each (i : ℕ) : ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ i f z‖ ≤ C := by
    have h := sm.continuousOn_iteratedFDerivWithin (m := i) (WithTop.coe_le_coe.mpr le_top) uo.uniqueDiffOn
    obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn (h.mono sub)
    exact ⟨C,fun z hz => by simpa only [iteratedFDerivWithin_of_isOpen i uo (sub hz)] using hC z hz⟩
  choose C bound using each
  let M := 1 + ∑ j ∈ Finset.range (n+1), max 0 (C j)
  have nonneg : 0 ≤ ∑ j ∈ Finset.range (n+1), max 0 (C j) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨M,by dsimp only [M]; linarith,?_⟩
  intro i hi z hz
  have single := Finset.single_le_sum (f := fun j => max 0 (C j)) (fun j _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (bound i z hz).trans ((le_max_right _ _).trans (by dsimp only [M]; linarith))

theorem phase_jets (uo : IsOpen U) (compact : IsCompact K) (sub : K ⊆ U)
    {S : D → ℝ} (hs : ContDiffOn ℝ ∞ S U) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ z ∈ K, ‖iteratedFDeriv ℝ n (oscillation r ∘ S) z‖ ≤ C * r^n := by
  obtain ⟨M,hM,bound⟩ := compact_jets uo compact sub hs n
  refine ⟨n.factorial * M^n,by positivity,?_⟩
  intro r hr z hz
  have sr : ContDiff ℝ ∞ (oscillation r) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have h := norm_iteratedFDerivWithin_comp_le sr.contDiffOn hs (n := n) (WithTop.coe_le_coe.mpr le_top)
    uniqueDiffOn_univ uo.uniqueDiffOn (mapsTo_univ S U) (sub hz) (C := r^n) (D := M)
    (fun i hi => by rw [iteratedFDerivWithin_univ,oscillator_jets (by linarith)]; exact pow_le_pow_right₀ hr hi)
    (fun i hi hn => by
      rw [iteratedFDerivWithin_of_isOpen i uo (sub hz)]
      exact (bound i hn z hz).trans (le_self_pow₀ hM (by omega)))
  rw [iteratedFDerivWithin_of_isOpen n uo (sub hz)] at h
  convert h using 1; ring

theorem packet_jets (uo : IsOpen U) (compact : IsCompact K) (sub : K ⊆ U)
    {S : D → ℝ} (hs : ContDiffOn ℝ ∞ S U) {u : D → ℂ} (hu : ContDiffOn ℝ ∞ u U) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun x => oscillation r (S x) * u x) z‖ ≤ C * r^n := by
  classical
  choose A pos bound using phase_jets uo compact sub hs
  obtain ⟨M,hM,magn⟩ := compact_jets uo compact sub hu n
  let C := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * A j * M
  refine ⟨C,Finset.sum_nonneg (fun j _ => by have := pos j; positivity),?_⟩
  intro r hr z hz
  have sr : ContDiff ℝ ∞ (oscillation r) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have prod := norm_iteratedFDerivWithin_mul_le (sr.comp_contDiffOn hs) hu uo.uniqueDiffOn (sub hz)
    (n := n) (WithTop.coe_le_coe.mpr le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ uo (sub hz)] at prod
  apply prod.trans
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have b₁ := (bound i r hr z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hin) (pos i))
  have b₂ := magn (n-i) (Nat.sub_le _ _) z hz
  calc
    _ ≤ ((n.choose i : ℝ) * (A i * r^n)) * M :=
      mul_le_mul (mul_le_mul_of_nonneg_left b₁ (by positivity)) b₂ (norm_nonneg _) (by have := pos i; positivity)
    _ = _ := by ring

end
end Conformal49.OscillatoryEstimates
