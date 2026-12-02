import Schlafli.MetricSeedEnergy

namespace Schlafli.MetricDiagonalScales
open Set Filter MetricSeedStartup MetricInitialization MetricSeedEnergy ThreePolynomialSeed ThreeParameterMap
open scoped Topology ContDiff
noncomputable section

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem step_pos (n : ℕ) : 0<step n := by unfold step; positivity
private theorem step_le (n : ℕ) : step n≤1 := by
  unfold step; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n]

structure Family (Ω K : Set Vec) (g : Vec → M3) (S R : ℝ) where
  s : ℕ → ℝ
  r : ℕ → ℝ
  hs : ∀ n, s n∈Ioo 0 (min S (step n))
  hr : ∀ n, r n∈Ioo 0 (min R (step n))
  maps : ∀ n x, x∈K → r n • x∈Ω
  jets : ∀ n x, x∈K → ∀ i j : Fin 3, ∀ d≤n,
    ‖iteratedFDeriv ℝ d (seedEntry (s n) (dir i) (dir j)) x‖ < step n ∧
    ‖iteratedFDeriv ℝ d (target g (s n) (r n) i j) x‖ < step n

theorem exists_family {Ω K : Set Vec} (o : IsOpen Ω) (origin : (0:Vec)∈Ω) (compact : IsCompact K)
    (g : Vec→M3) (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω) (base : g 0=1)
    {S R : ℝ} (hS : 0<S) (hR : 0<R) : Nonempty (Family Ω K g S R) := by
  have take (n : ℕ) := scales o origin compact g hg base n (step_pos n) (lt_min hS (step_pos n)) (lt_min hR (step_pos n))
  choose s hs r hr j using take
  exact ⟨⟨s,r,hs,hr,fun n x hx => (j n x hx).1,fun n x hx => (j n x hx).2⟩⟩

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
    unfold quad ThreePolynomialSeed.dot act
    repeat' first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | apply ContDiff.mul | apply ContDiff.add
  unfold ParameterBlowup.reduced ThreePolynomialSeed.dot
  repeat' first | exact contDiff_const | exact sc | exact dx cubic cubic_smooth _ _ |
    exact dn _ _ | apply ContDiff.add | apply ContDiff.mul

variable {Ω K : Set Vec} {g : Vec → M3} {S R : ℝ}
private theorem jet_le (d : ℕ) : (d : WithTop ℕ∞) ≤ InfOrder := WithTop.coe_le_coe.mpr le_top

def Family.chart (F : Family Ω K g S R) (n : ℕ) := (fun x : Vec => F.r n • x) ⁻¹' Ω
theorem Family.chart_open (F : Family Ω K g S R) (o : IsOpen Ω) (n : ℕ) : IsOpen (F.chart n) :=
  o.preimage (continuous_const_smul _)
theorem Family.target_smooth (F : Family Ω K g S R) (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω)
    (n : ℕ) (i j : Fin 3) : ContDiffOn ℝ InfOrder (target g (F.s n) (F.r n) i j) (F.chart n) :=
  (((hg i j).sub contDiffOn_const).div_const _).comp (contDiff_const_smul _).contDiffOn (fun _ h => h)

/-- At fixed d only n<d require individual compact bounds. The single C
controls every matrix component, both seed and normalized target, and all n. -/
theorem Family.uniform (F : Family Ω K g S R) (o : IsOpen Ω) (compact : IsCompact K)
    (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω) (d : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n (i j : Fin 3) x, x∈K →
      ‖iteratedFDeriv ℝ d (target g (F.s n) (F.r n) i j) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ d (seedEntry (F.s n) (dir i) (dir j)) x‖ ≤ C := by
  let Idx := Fin d × Fin 3 × Fin 3
  have each (a : Idx) : ∃ B : ℝ, ∀ x∈K,
      ‖iteratedFDeriv ℝ d (target g (F.s a.1) (F.r a.1) a.2.1 a.2.2) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ d (seedEntry (F.s a.1) (dir a.2.1) (dir a.2.2)) x‖ ≤ B := by
    have op := F.chart_open o a.1
    have sm := F.target_smooth hg a.1 a.2.1 a.2.2
    have inside : K ⊆ F.chart a.1 := F.maps a.1
    have cont := (sm.continuousOn_iteratedFDerivWithin (jet_le d) op.uniqueDiffOn).mono inside
    have cont' : ContinuousOn (iteratedFDeriv ℝ d (target g (F.s a.1) (F.r a.1) a.2.1 a.2.2)) K :=
      cont.congr (fun x hx => (iteratedFDerivWithin_of_isOpen d op (inside hx)).symm)
    obtain ⟨b,bd⟩ := compact.exists_bound_of_continuousOn cont'
    obtain ⟨c,cd⟩ := compact.exists_bound_of_continuousOn
      ((seed_smooth (F.s a.1) a.2.1 a.2.2).continuous_iteratedFDeriv (jet_le d)).continuousOn
    exact ⟨max b c,fun x hx => ⟨(bd x hx).trans (le_max_left _ _),(cd x hx).trans (le_max_right _ _)⟩⟩
  choose B bound using each
  let C := 1+∑ a : Idx, |B a|
  have one : 1≤C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C,zero_le_one.trans one,?_⟩
  intro n i j x hx
  by_cases h : d≤n
  · have b := F.jets n x hx i j d h
    exact ⟨b.2.le.trans ((step_le n).trans one),b.1.le.trans ((step_le n).trans one)⟩
  · let a : Idx := (⟨n,by omega⟩,i,j)
    have bc : B a≤C := (le_abs_self _).trans ((Finset.single_le_sum (f:=fun c : Idx => |B c|)
      (fun c _ => abs_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one))
    exact ⟨((bound a x hx).1).trans bc,((bound a x hx).2).trans bc⟩

theorem Family.residual_small (F : Family Ω K g S R) (o : IsOpen Ω)
    (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω) (q : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x∈K, ∀ i j : Fin 3, ∀ d≤q,
      ‖iteratedFDeriv ℝ d (errorEntry g (F.s n) (F.r n) i j) x‖<ε := by
  have small := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (show 0 < ε/2 by linarith))
  filter_upwards [eventually_ge_atTop q,small] with n hn hsmall
  intro x hx i j d hd
  have bd := F.jets n x hx i j d (hd.trans hn)
  have ta := ((F.target_smooth hg n i j).contDiffAt ((F.chart_open o n).mem_nhds (F.maps n x hx))).of_le (jet_le d)
  have se := (seed_smooth (F.s n) i j).contDiffAt (x:=x) |>.of_le (jet_le d)
  let f := target g (F.s n) (F.r n) i j
  let b := seedEntry (F.s n) (dir i) (dir j)
  have eq : errorEntry g (F.s n) (F.r n) i j = f+(-1:ℝ) • b := by ext y; simp [errorEntry,f,b,sub_eq_add_neg]
  rw [eq,iteratedFDeriv_add_apply (f:=f) (g:=(-1:ℝ) • b) ta (se.const_smul (-1:ℝ)),iteratedFDeriv_const_smul_apply se]
  apply lt_of_le_of_lt (norm_add_le _ _)
  simp only [neg_one_smul,norm_neg]
  change step n < ε/2 at hsmall
  dsimp only [f,b]
  linarith [bd.1,bd.2]

/-- Choose the common all-order constants first. Any cutoff and any finite
accuracy requirement selected from those constants may then select a scale. -/
theorem initialization {Ω K : Set Vec} (o : IsOpen Ω) (origin : (0:Vec)∈Ω) (compact : IsCompact K)
    (g : Vec→M3) (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω) (base : g 0=1)
    {S R : ℝ} (hS : 0<S) (hR : 0<R) :
    ∃ F : Family Ω K g S R, ∃ C : ℕ→ℝ, (∀ d,0≤C d) ∧
      (∀ d n (i j : Fin 3) x, x∈K →
        ‖iteratedFDeriv ℝ d (target g (F.s n) (F.r n) i j) x‖≤C d ∧
        ‖iteratedFDeriv ℝ d (seedEntry (F.s n) (dir i) (dir j)) x‖≤C d) ∧
      ∀ (T : ℝ) (q : ℕ) (ε : ℝ), 0<ε → ∃ n : ℕ, T≤(n:ℝ) ∧
        ∀ x∈K, ∀ i j : Fin 3, ∀ d≤q, ‖iteratedFDeriv ℝ d (errorEntry g (F.s n) (F.r n) i j) x‖<ε := by
  obtain ⟨F⟩ := exists_family o origin compact g hg base hS hR
  choose C hC all using F.uniform o compact hg
  refine ⟨F,C,hC,all,?_⟩
  intro T q ε he
  obtain ⟨N,hN⟩ := exists_nat_ge T
  obtain ⟨n,hn,bd⟩ := ((eventually_ge_atTop N).and (F.residual_small o hg q he)).exists
  exact ⟨n,hN.trans (by exact_mod_cast hn),bd⟩

open MeasureTheory

private def integratedBound (μ : Measure Vec) (K : Set Vec) (q : ℕ) (δ : ℝ) :=
  ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ d∈Finset.range (q+1), ∑ _w : Fin d→Fin 3, μ.real K*δ^2

/-- The same preselected family achieves any threshold for the actual
square-summed coordinate Sobolev norm, even when it is specified after T. -/
theorem Family.residual_sobolev (F : Family Ω K g S R) (o : IsOpen Ω) (compact : IsCompact K)
    (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω)
    (μ : Measure Vec) [IsLocallyFiniteMeasure μ] (q : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (energySum μ K q (errorEntry g (F.s n) (F.r n))) < ε := by
  have c : Continuous (fun δ : ℝ => Real.sqrt (integratedBound μ K q δ)) := by
    unfold integratedBound; fun_prop
  have small := (c.continuousAt (x:=0)).eventually_lt (continuousAt_const (y:=ε))
    (show Real.sqrt (integratedBound μ K q 0)<ε by simpa [integratedBound] using hε)
  have right := small.filter_mono (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  obtain ⟨δ,hδ,pos⟩ := (right.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  filter_upwards [F.residual_small o hg q (show 0<δ from pos)] with n hn
  apply lt_of_le_of_lt (Real.sqrt_le_sqrt ?_) hδ
  unfold energySum integratedBound
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro d hd
  apply Finset.sum_le_sum; intro w _
  have op := F.chart_open o n
  have sm := (F.target_smooth hg n i j).sub (seed_smooth (F.s n) i j).contDiffOn
  have inside : K⊆F.chart n := F.maps n
  have cont := (sm.continuousOn_iteratedFDerivWithin (jet_le d) op.uniqueDiffOn).mono inside
  let f := errorEntry g (F.s n) (F.r n) i j
  let a (l : Fin d) : Vec := Pi.single (w l) (1:ℝ)
  have cont' : ContinuousOn (iteratedFDeriv ℝ d f) K :=
    cont.congr (fun x hx => (iteratedFDerivWithin_of_isOpen d op (inside hx)).symm)
  have co := (continuous_eval_const a).comp_continuousOn cont'
  change (∫ x in K, ‖iteratedFDeriv ℝ d f x a‖^2 ∂μ) ≤ _
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on ((co.norm.pow 2).integrableOn_compact compact)
    (continuousOn_const.integrableOn_compact compact) compact.measurableSet
  intro x hx
  apply pow_le_pow_left₀ (norm_nonneg _)
  have bd := (iteratedFDeriv ℝ d f x).le_opNorm a
  simp only [a,Pi.norm_single,norm_one,Finset.prod_const_one,mul_one] at bd
  exact bd.trans (hn x hx i j d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).le

/-- Both pointwise and true Sobolev thresholds may be set after the initial
cutoff. All three bounds use the same member of the original metric family. -/
theorem Family.after_cutoff (F : Family Ω K g S R) (o : IsOpen Ω) (compact : IsCompact K)
    (hg : ∀ i j,ContDiffOn ℝ InfOrder (fun x => g x i j) Ω) (μ : Measure Vec) [IsLocallyFiniteMeasure μ]
    (T : ℝ) (q : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ n : ℕ, T≤(n:ℝ) ∧ q≤n ∧
      (∀ x∈K, ∀ i j : Fin 3, ∀ d≤q,
        ‖iteratedFDeriv ℝ d (target g (F.s n) (F.r n) i j) x‖<ε ∧
        ‖iteratedFDeriv ℝ d (seedEntry (F.s n) (dir i) (dir j)) x‖<ε ∧
        ‖iteratedFDeriv ℝ d (errorEntry g (F.s n) (F.r n) i j) x‖<ε) ∧
      Real.sqrt (energySum μ K q (errorEntry g (F.s n) (F.r n)))<ε := by
  obtain ⟨N,hN⟩ := exists_nat_ge T
  have later : ∀ᶠ n : ℕ in atTop, step n<ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds he)
  obtain ⟨n,nN,nq,hsmall,hc,hs⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop q).and
    (later.and ((F.residual_small o hg q he).and (F.residual_sobolev o compact hg μ q he))))).exists
  refine ⟨n,hN.trans (by exact_mod_cast nN),nq,?_,hs⟩
  intro x hx i j d hd
  have h := F.jets n x hx i j d (hd.trans nq)
  exact ⟨h.2.trans hsmall,h.1.trans hsmall,hc x hx i j d hd⟩

#print axioms Family.after_cutoff
#print axioms Family.residual_sobolev
#print axioms initialization
end
end Schlafli.MetricDiagonalScales
