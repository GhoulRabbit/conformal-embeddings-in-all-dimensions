import Schlafli.DifferentiatedGalerkinSobolev
namespace Schlafli.DifferentiatedGalerkinTimeIntegral
open Set MeasureTheory PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkin
open DifferentiatedGalerkinTame DifferentiatedGalerkinClosed FiniteHilbertEnergy GalerkinCoercivity
open DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSobolev
open DifferentiatedGalerkinData DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinLimit FilteredEvolution Filter
open SmoothGalerkinLimit SmoothGalerkinLimitTrials SmoothGalerkinLimitPhysical SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution
open scoped InnerProductSpace Topology
noncomputable section
private theorem rate_split (W : Finset Mode) (S : Kernel Hilbert) (v p q : CutoffCommutator.Freq → Hilbert) :
    spatialRate (positions W) S v (p+q) = spatialRate (positions W) S v p +
      (quadratic (positions W) v (applyK (positions W) S q) +
       quadratic (positions W) q (applyK (positions W) S v)) := by
  simp only [spatialRate,quadratic,applyK,Pi.add_apply,map_add,Finset.sum_add_distrib,
    inner_add_right,inner_add_left,Complex.add_re]
  ring

theorem adaptive {a b : ℝ} (W : Finset Mode) (S D : ℝ → Kernel Hilbert)
    (σ : Mode → ℝ) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    {c M G H P : ℝ} (Q : ℝ → ℝ) (cQ : ContinuousOn Q (Icc a b)) (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H) (hp : 0≤P)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (u f : ℝ → State W)
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+f r) (Icc a b) r)
    (source : ∀ r ∈ Icc a b, massOf (f r) ≤ P*massOf (u r)+Q r) (t : ℝ) (ht : t ∈ Icc a b) :
    let K := (G+H+M+M*P)/c
    c*massOf (u t) ≤ Real.exp (K*(t-a))*(M*massOf (u a)) +
      ∫ r in a..t, Real.exp (K*(t-r))*(M*Q r) := by
  let v := fun r => blocks (u r)
  let z := fun r => blocks (velocity σ (A r) (B r) (u r))
  let F := fun r => blocks (f r)
  let E := fun r => quadratic (positions W) (v r) (applyK (positions W) (S r) (v r))
  let ed := fun r => quadratic (positions W) (v r) (applyK (positions W) (D r) (v r)) +
    spatialRate (positions W) (S r) (v r) (z r+F r)
  let K := (G+H+M+M*P)/c
  have hn : 0≤K := by dsimp [K]; positivity
  have dep (r) (hr : r ∈ Icc a b) : HasDerivWithinAt E (ed r) (Icc a b) r :=
    balance (positions W) (forms.derivative r hr) (blocks_deriv u _ _ (du r hr))
  have rate (r) (hr : r∈Icc a b) : ed r ≤ K * E r + M*Q r := by
    have p₁ := cross (positions W) (S r) (v r) (F r) hm (forms.bounded r hr _)
    have p₂ := cross (positions W) (S r) (F r) (v r) hm (forms.bounded r hr _)
    have src := mul_le_mul_of_nonneg_left (source r hr) hm
    have cr := mul_le_mul_of_nonneg_left (forms.coercive r hr (u r)) hn
    have KC : K*c=G+H+M+M*P := by dsimp [K]; field_simp
    rw [←mul_assoc,KC] at cr
    dsimp only [ed]; rw [rate_split]
    change _ ≤ K * quadratic (positions W) (v r) (applyK (positions W) (S r) (v r)) + M*Q r
    change M*mass (positions W) (F r) ≤ M*(P*mass (positions W) (v r)+Q r) at src
    change (G+H+M+M*P)*mass (positions W) (v r) ≤ K*E r at cr
    have d0 := forms.time r hr (u r)
    have h0 := forms.principal r hr (u r)
    change quadratic (positions W) (v r) (applyK (positions W) (D r) (v r)) ≤ G*mass (positions W) (v r) at d0
    change spatialRate (positions W) (S r) (v r) (z r) ≤ H*mass (positions W) (v r) at h0
    dsimp only [E] at cr
    linarith only [p₁,p₂,d0,h0,src,cr]
  let w (r : ℝ) := Real.exp (K*(t-r))
  have dw (r : ℝ) : HasDerivAt w (-K*w r) r := by
    simpa [w,mul_comm,mul_assoc] using (((hasDerivAt_id r).const_sub t).const_mul K).exp
  have de (r : ℝ) (hr : r∈Icc a b) := (dw r).hasDerivWithinAt.mul (dep r hr)
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have cw : ContinuousOn w (Icc a t) := fun r _ => (dw r).continuousAt.continuousWithinAt
  have cq : ContinuousOn (fun r => w r*(M*Q r)) (Icc a t) := cw.mul (continuousOn_const.mul (cQ.mono sub))
  have integ := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico
    (g:=fun r => w r*E r) (g':=fun r => -K*w r*E r+w r*ed r) ht.1
    (fun r hr => (de r (sub hr)).continuousWithinAt.mono sub)
    (fun r hr => (de r (sub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hr.1,hr.2.trans_le ht.2⟩))
    (cq.integrableOn_compact isCompact_Icc) (fun r hr => by
      have h := mul_le_mul_of_nonneg_left (rate r (sub (Ico_subset_Icc_self hr))) (Real.exp_pos (K*(t-r))).le
      change w r*ed r ≤ w r*(K*E r+M*Q r) at h
      change -K*w r*E r+w r*ed r ≤ w r*(M*Q r)
      nlinarith only [h])
  have init : E a ≤ M*massOf (u a) := PhysicalProjectionMass.initial_upper _ _ _ hm
    (forms.bounded a ⟨le_rfl,ht.1.trans ht.2⟩ _)
  have wt : w t=1 := by simp [w]
  change w t*E t-w a*E a ≤ _ at integ
  rw [wt,one_mul] at integ
  change c*massOf (u t) ≤ w a*(M*massOf (u a))+_
  refine (forms.coercive t ht _).trans ?_
  have h := mul_le_mul_of_nonneg_left init (Real.exp_pos (K*(t-a))).le
  change w a*E a ≤ w a*(M*massOf (u a)) at h
  linarith only [integ,h]

def thirdCeiling (a b c M G H low E₃ F₃ : ℝ) :=
  sSup ((fun r => DifferentiatedGalerkinSobolev.estimate a b c M G H low 2 E₃ E₃ F₃ F₃ r / c) '' Icc a b)

private theorem le_ceiling {a b c M G H low E₃ F₃ : ℝ} (r : ℝ) (hr : r∈Icc a b) :
    DifferentiatedGalerkinSobolev.estimate a b c M G H low 2 E₃ E₃ F₃ F₃ r/c ≤ thirdCeiling a b c M G H low E₃ F₃ := by
  let g := fun s => DifferentiatedGalerkinSobolev.estimate a b c M G H low 2 E₃ E₃ F₃ F₃ s/c
  have cg : Continuous g := by
    change Continuous fun t : ℝ => gronwallBound _ _ _ (t-a)/c
    apply Continuous.div_const
    exact (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gronwallBound _ _ _ t).continuousAt).comp (continuous_id.sub continuous_const)
  exact le_csSup ((isCompact_Icc : IsCompact (Icc a b)).bddAbove_image cg.continuousOn) (mem_image_of_mem g hr)

def integralBound (a b c M G H low E₃ F₃ : ℝ) (d : ℕ) (E F : ℝ → ℝ) (t : ℝ) :=
  let K := (G+H+M+M*(2*scale d*low))/c
  let L := thirdCeiling a b c M G H low E₃ F₃
  ∫ r in a..t, Real.exp (K*(t-r))*(M*(2*(scale d*matrixFactor*L*E r+F r)))

theorem finite {a b : ℝ} (W : Finset Mode) (d : ℕ) (σ : Mode → ℝ) (hs : ∀ k∈W, |σ k|≤1)
    (A : ℝ → Fin 2 → Block) (B : ℝ → Block) (f : ℝ → Comps → Field) (S D : ℝ → Kernel Hilbert)
    {c M G H low E₃ F₃ : ℝ} (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H) (hl : 0≤low)
    (forms : Forms (a:=a) (b:=b) W S D σ A B c M G H)
    (control : ∀ r∈Icc a b, Summable (weighted 1 (envelope (A r) (B r))) ∧ (moment 1 (A r) (B r))^2≤low)
    (third : ∀ r∈Icc a b, Spectrum 3 (A r) (B r) (f r) E₃ F₃)
    (E F : ℝ → ℝ) (ce : ContinuousOn E (Icc a b)) (cf : ContinuousOn F (Icc a b))
    (high : ∀ r∈Icc a b, Spectrum (d+1) (A r) (B r) (f r) (E r) (F r))
    (u : ℝ → State W) (ini : u a=0)
    (eqn : ∀ r∈Icc a b, HasDerivWithinAt u (velocity σ (A r) (B r) (u r)+TorusEvolutionEnergy.force σ (f r)) (Icc a b) r)
    (t : ℝ) (ht : t∈Icc a b) : c*sobMass (d+1) (u t) ≤ integralBound a b c M G H low E₃ F₃ d E F t := by
  let L := thirdCeiling a b c M G H low E₃ F₃
  let Q := fun r => 2*(scale d*matrixFactor*L*E r+F r)
  have cQ : ContinuousOn Q (Icc a b) := continuousOn_const.mul ((continuousOn_const.mul ce).add cf)
  have nn (m : ℕ) (v : State W) : 0≤sobMass m v := by unfold sobMass; rw [mass_sum]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Lbound (r) (hr : r∈Icc a b) : sobMass 3 (u r) ≤ L := by
    have step := DifferentiatedGalerkinSobolev.finite W 2 σ hs A B f S D hc hm hg hh hl forms control third third u ini eqn r hr
    exact ((le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le step)).trans (le_ceiling _ hr)
  have Lpos : 0≤L := (nn 3 (u t)).trans (Lbound t ht)
  have sc : 0≤scale d := by unfold scale; positivity
  have rad : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  let g := fun r => TorusEvolutionEnergy.force (W:=W) σ (f r)
  let v := fun r => multiplier (sob (d+1)) (u r)
  let rem := fun r => comm (sob (d+1)) σ (A r) (B r) (u r)+multiplier (sob (d+1)) (g r)
  have est := adaptive W S D σ A B Q cQ hc hm hg hh (by positivity : 0≤2*scale d*low) forms v rem
    (fun r hr => differentiated _ _ _ _ (eqn r hr))
  have residual (r) (hr : r∈Icc a b) : massOf (rem r) ≤ 2*scale d*low*massOf (v r)+Q r := by
    have mat := matrix_spectral (d+1) (A r) (B r) (high r hr).coeffSum
    have h := DifferentiatedGalerkinSharp.tame d σ hs (A r) (B r) (u r) (control r hr).1 mat.1
    have coeff : DifferentiatedGalerkinData.radius*DifferentiatedGalerkinSharp.coefficientEnergy (d+1) (A r) (B r) ≤ matrixFactor*E r := by
      refine (mul_le_mul_of_nonneg_left mat.2 rad).trans ?_
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_left (high r hr).coeffBound
      positivity
    have ep : 0≤E r := (Finset.sum_nonneg (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)).trans (high r hr).coeffBound
    have mf : 0≤matrixFactor := by unfold matrixFactor; positivity
    have cross := mul_le_mul coeff (Lbound r hr) (nn 3 _) (mul_nonneg mf ep)
    have self := mul_le_mul_of_nonneg_right (control r hr).2 (nn (d+1) (u r))
    have bound := h.trans (mul_le_mul_of_nonneg_left (add_le_add cross self) sc)
    have fr := (DifferentiatedGalerkinSharpBounds.force (d+1) σ hs (f r) (high r hr).sourceSum).trans (high r hr).sourceBound
    refine (mass_add _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add bound fr) (by norm_num : (0:ℝ)≤2)).trans_eq ?_)
    unfold v Q sobMass scale; ring
  have endbound := est residual t ht
  have za : massOf (v a)=0 := by simp [v,ini,mass_sum,multiplier]
  simpa only [za,mul_zero,zero_add] using endbound

/-- The true infinite Fourier solution inherits the time-integrated high-order estimate. -/
theorem solution {a b : ℝ} (hab : a<b) (W : ℕ → Finset Mode) (σ : ℕ → Mode → ℝ)
    (hs : ∀ n k, |σ n k|≤1) (off : ∀ n k, k∉W n → σ n k=0)
    (approx : ∀ k, Tendsto (fun n => (σ n k:ℂ)) atTop (𝓝 1))
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b) (f : Comps → Slab a b)
    (ha : ∀ j p k, ContDiffOn ℝ Order (fun t => first hab.le A t j p k) (Icc a b))
    (hb : ∀ p k, ContDiffOn ℝ Order (fun t => lower hab.le B t p k) (Icc a b))
    (hf : ∀ p, ContDiffOn ℝ Order (fun t => src hab.le f t p) (Icc a b))
    (S D : ℕ → ℝ → FiniteHilbertEnergy.Kernel Hilbert) {c M G H : ℝ}
    (hc : 0<c) (hm : 0≤M) (hg : 0≤G) (hh : 0≤H)
    (forms : ∀ n, Forms (a:=a) (b:=b) (W n) (S n) (D n) (σ n) (first hab.le A) (lower hab.le B) c M G H)
    (P F : ℕ → ℝ) (data : ∀ m, 0<m → ∀ r∈Icc a b,
      AtOrder m (first hab.le A r) (lower hab.le B r) (src hab.le f r) (P m) (F m)) :
    ∃ z : Index → Trace a b,
      let V := fun i => field (fun k => z (i,k)) (fun _ => 1)
      let D := fun j i => field (fun k => z (i,k)) (fun k => mult k j)
      (∀ i, slice hab.le (V i) a=0) ∧
      (∀ i t, t∈Icc a b → HasDerivWithinAt (slice hab.le (V i)) (slice hab.le (Rhs A B f V D i) t) (Icc a b) t) ∧
      (∀ i (t : Time a b) x y, HasDerivAt (fun r => V i (t,point r y)) (D 0 i (t,point x y)) x ∧
        HasDerivAt (fun r => V i (t,point x r)) (D 1 i (t,point x y)) y) ∧
      (∀ i (t : Time a b), ContDiff ℝ Order (fun p : ℝ×ℝ => V i (t,point p.1 p.2))) ∧
      ∀ (d : ℕ) (low E₃ F₃ : ℝ) (Em Fm : ℝ → ℝ), ContinuousOn Em (Icc a b) → ContinuousOn Fm (Icc a b) → 0≤low →
        (∀ r∈Icc a b, Summable (weighted 1 (envelope (first hab.le A r) (lower hab.le B r))) ∧
          (moment 1 (first hab.le A r) (lower hab.le B r))^2≤low) →
        (∀ r∈Icc a b, Spectrum 3 (first hab.le A r) (lower hab.le B r) (src hab.le f r) E₃ F₃) →
        (∀ r∈Icc a b, Spectrum (d+1) (first hab.le A r) (lower hab.le B r) (src hab.le f r) (Em r) (Fm r)) →
        ∀ i t, t∈Icc a b → Summable (smass (d+1) (slice hab.le (V i) t)) ∧
          c*normSq (d+1) (slice hab.le (V i) t) ≤ integralBound a b c M G H low E₃ F₃ d Em Fm t := by
  obtain ⟨u,ini,sm,ode,en⟩ := DifferentiatedGalerkinFamily.family hab W σ (fun n k _ => hs n k)
    (first hab.le A) (lower hab.le B) (src hab.le f) ha hb hf S D hc hm hg hh forms (fun m => P (m+3)) (fun m => F (m+3))
    (fun m _ r hr => ⟨(data (m+3) (by omega) r hr).matrices,(data (m+3) (by omega) r hr).lower,(data (m+3) (by omega) r hr).forcing⟩)
  have eqn (n r) (hr : r∈Icc a b) : HasDerivWithinAt (u n)
      (fun i => (σ n i.2.val:ℂ)*coeff i.2.val (slabRhs hab.le A B f (damp (σ n) (u n r)) r i.1)) (Icc a b) r := by
    simpa only [velocity,TorusEvolutionEnergy.force,src,first,lower,slabRhs,map_add,mul_add,Pi.add_def] using ode n r hr
  have init (i : Comps) : Tendsto (fun n => synth (u n a) i) atTop (𝓝 0) := by
    have z (n : ℕ) : synth (u n a) i = 0 := by
      ext x; simp [synth,ini,ContinuousMap.sum_apply]
    simpa only [z] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:Field)) atTop (𝓝 0))
  obtain ⟨φ,_,z,vz,vt,vs,converges⟩ := classical_limit hab.le W σ hs off approx A B f u
    (fun n => (sm n).continuousOn) eqn (fun _ => 0) init en
  refine ⟨z,vz,vt,vs,?_,?_⟩
  · intro i t
    exact SmoothGalerkinLimitJets.actual_spatial_smooth W u (fun n => (sm n).continuousOn) en i φ _ (converges i) t
  intro d low E₃ F₃ Em Fm cE cF hl lo th hi i t ht
  apply DifferentiatedGalerkinSharpTrace.pass hab.le u (fun n => (sm n).continuousOn) φ i (d+1) t ht _
    (converges i (fun _ => 1) 0 1 (by simp)) hc
  intro n
  exact finite (W n) d (σ n) (fun k _ => hs n k) _ _ _ (S n) (D n)
    hc hm hg hh hl (forms n) lo th Em Fm cE cF hi (u n) (ini n) (ode n) t ht

#print axioms solution
#print axioms finite

#print axioms adaptive
end
end Schlafli.DifferentiatedGalerkinTimeIntegral

