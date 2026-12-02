import Schlafli.MetricSeedStartup
import Schlafli.MetricInitialization
import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace Schlafli.MetricSeedEnergy
open ThreePolynomialSeed ThreeParameterMap MetricSeedStartup MetricInitialization
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

def errorEntry (g : Vec → M3) (s r : ℝ) (i j : Fin 3) :=
  target g s r i j - seedEntry s (dir i) (dir j)

def energySum (μ : Measure Vec) (K : Set Vec) (n : ℕ)
    (entries : Fin 3 → Fin 3 → Vec → ℝ) :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ d ∈ Finset.range (n+1), ∑ w : Fin d → Fin 3,
    ∫ x in K, ‖iteratedFDeriv ℝ d (entries i j) x (fun l => Pi.single (w l) (1:ℝ))‖^2 ∂μ

private def countBound (μ : Measure Vec) (K : Set Vec) (n : ℕ) (q : ℝ) :=
  ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ d ∈ Finset.range (n+1), ∑ _w : Fin d → Fin 3,
    μ.real K*(2*q)^2

private theorem seed_smooth (s : ℝ) (i j : Fin 3) :
    ContDiff ℝ InfOrder (seedEntry s (dir i) (dir j)) := by
  unfold seedEntry reducedMap
  have dx (F : Vec → Vec) (hF : ContDiff ℝ InfOrder F) (k : Fin 3) (p : Vec) :
      ContDiff ℝ InfOrder (fun x => fderiv ℝ F x p k) :=
    (ContinuousLinearMap.proj (R:=ℝ) k : Vec →L[ℝ] ℝ).contDiff.comp
      ((hF.fderiv_right (m:=InfOrder) (by simp [InfOrder])).clm_apply contDiff_const)
  have dn (k : Fin 2) (p : Vec) :
      ContDiff ℝ InfOrder (fun x => fderiv ℝ seedNormal x p k) :=
    (ContinuousLinearMap.proj (R:=ℝ) k : Normal →L[ℝ] ℝ).contDiff.comp
      (((normal_smooth (n:=InfOrder)).fderiv_right (m:=InfOrder) (by simp [InfOrder])).clm_apply contDiff_const)
  have sc : ContDiff ℝ InfOrder (quad ThreeReferenceData.schouten) := by
    unfold quad dot act
    repeat' first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | apply ContDiff.mul | apply ContDiff.add
  unfold ParameterBlowup.reduced dot
  repeat' first | exact contDiff_const | exact sc | exact dx cubic cubic_smooth _ _ |
    exact dn _ _ | apply ContDiff.add | apply ContDiff.mul

/-- One positive s and one smaller metric scale r simultaneously make the
true coordinate Sobolev norm of the initial residual small and bound the
higher target norm from MetricInitialization, on the original compact set. -/
theorem startup {μ : Measure Vec} [IsLocallyFiniteMeasure μ] {Ω K : Set Vec}
    (o : IsOpen Ω) (origin : (0:Vec) ∈ Ω) (hk : IsCompact K) (g : Vec → M3)
    (hg : ∀ i j, ContDiffOn ℝ InfOrder (fun x => g x i j) Ω)
    (base : g 0=1) (low high : ℕ) {ε η S R : ℝ} (he : 0 < ε) (he' : 0 < η)
    (hS : 0 < S) (hR : 0 < R) :
    ∃ s ∈ Ioo 0 S, ∃ r ∈ Ioo 0 R, (∀ x ∈ K, r • x ∈ Ω) ∧
      coordinateSobolev μ K high g s r < η ∧
      Real.sqrt (energySum μ K low (errorEntry g s r)) < ε := by
  have C : Continuous (fun t : ℝ => Real.sqrt (countBound μ K low t)) := by
    unfold countBound; fun_prop
  have sm := (C.continuousAt (x:=0)).eventually_lt (continuousAt_const (y:=ε))
      (show Real.sqrt (countBound μ K low 0) < ε by simpa [countBound] using he)
  have posSm := sm.filter_mono (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  obtain ⟨δ,bd,hδ⟩ := (posSm.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨s,sS,_,_,jets⟩ := scales o origin hk g hg base low (show 0 < δ from hδ) hS hR
  have goalH := (coordinateSobolev_tendsTo_zero o origin hk base hg μ s high).eventually (Iio_mem_nhds he')
  have rs := (small_metric_jets o origin hk base hg s low (show 0 < δ from hδ)).and
    (goalH.and ((isOpen_Iio (a:=R)).mem_nhds hR))
  have rs' := rs.filter_mono (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  obtain ⟨r,⟨metric,hh,rmax⟩,rmin⟩ := (rs'.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  let O := (fun y : Vec => r • y) ⁻¹' Ω
  have oo : IsOpen O := o.preimage (continuous_const_smul r)
  have incl : K ⊆ O := fun x hx => (metric 0 0 x hx).1
  refine ⟨s,sS,r,⟨rmin,rmax⟩,incl,hh,?_⟩
  apply lt_of_le_of_lt (Real.sqrt_le_sqrt ?_) bd
  unfold energySum countBound
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro k hk'
  apply Finset.sum_le_sum; intro w _
  have kn : k ≤ low := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk'
  let h := target g s r i j
  let F := seedEntry s (dir i) (dir j)
  let a (l : Fin k) : Vec := Pi.single (w l) (1:ℝ)
  have sh : ContDiffOn ℝ InfOrder h O := (((hg i j).sub contDiffOn_const).div_const s).comp
    (contDiff_const_smul r).contDiffOn (fun _ hy => hy)
  have sf : ContDiff ℝ InfOrder F := seed_smooth s i j
  have sr : ContDiffOn ℝ InfOrder (h-F) O := sh.sub sf.contDiffOn
  have kk : (k : WithTop ℕ∞) ≤ InfOrder := WithTop.coe_le_coe.mpr le_top
  have cp := (sr.continuousOn_iteratedFDerivWithin kk oo.uniqueDiffOn).mono incl
  have ce : ContinuousOn (iteratedFDeriv ℝ k (h-F)) K := cp.congr
    (fun x hx => (iteratedFDerivWithin_of_isOpen k oo (incl hx)).symm)
  have co := (continuous_eval_const a).comp_continuousOn ce
  change (∫ x in K, ‖iteratedFDeriv ℝ k (h-F) x a‖^2 ∂μ) ≤ _
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on ((co.norm.pow 2).integrableOn_compact hk)
    (continuousOn_const.integrableOn_compact hk) hk.measurableSet
  intro x hx
  apply pow_le_pow_left₀ (norm_nonneg _)
  have p := (iteratedFDeriv ℝ k (h-F) x).le_opNorm a
  simp only [a,Pi.norm_single,norm_one,Finset.prod_const_one,mul_one] at p
  apply p.trans
  have hf := (sf.contDiffAt (x:=x)).of_le kk
  have hx' := (sh.contDiffAt (oo.mem_nhds (incl hx))).of_le kk
  have eqn : h-F = h + (-1:ℝ) • F := by ext y; simp [sub_eq_add_neg]
  rw [eqn, iteratedFDeriv_add_apply (f:=h) (g:=(-1:ℝ) • F) hx' (hf.const_smul (-1:ℝ)),
    iteratedFDeriv_const_smul_apply hf]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul]
  have p0 : ‖iteratedFDeriv ℝ k F x‖ < δ := ((jets x hx).2 i j k kn).1
  have p1 : ‖iteratedFDeriv ℝ k h x‖ < δ := (metric i j x hx).2 k kn
  linarith

#print axioms startup
end
end Schlafli.MetricSeedEnergy

