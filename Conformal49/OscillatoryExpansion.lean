import Conformal49.OscillatoryWords

/-! Exact finite expansion of a differential word acting on an oscillatory function. -/
namespace Conformal49.OscillatoryExpansion
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily OscillatoryWords
open scoped Topology ContDiff
noncomputable section

def packet (l : ℂ) (S u : TimePhase → ℝ) (z : TimePhase) : ℂ :=
  Complex.exp (l * (S z : ℂ)) * (u z : ℂ)

def operate (p : Op) (f : TimePhase → ℂ) (z : TimePhase) : ℂ :=
  (p.scalar z : ℂ) * f z + fderiv ℝ f z (spatial (p.vector z))

def word : List Op → (TimePhase → ℂ) → TimePhase → ℂ
  | [], f => f
  | p::w, f => operate p (word w f)

def coeff : List Op → (TimePhase → ℝ) → (TimePhase → ℝ) → ℕ → TimePhase → ℝ
  | [], _, u, 0 => u
  | [], _, _, _+1 => fun _ => 0
  | p::w, S, u, 0 => p.apply (coeff w S u 0)
  | p::w, S, u, n+1 => fun z => p.apply (coeff w S u (n+1)) z + p.frequency S z * coeff w S u n z

theorem smooth_coeff {U : Set TimePhase} (op : IsOpen U) (w : List Op)
    (hw : ∀ p ∈ w, Op.SmoothOn p U) {S u : TimePhase → ℝ}
    (hs : ContDiffOn ℝ ord S U) (hu : ContDiffOn ℝ ord u U) (n : ℕ) :
    ContDiffOn ℝ ord (coeff w S u n) U := by
  induction w generalizing n with
  | nil => cases n <;> first | exact hu | exact contDiffOn_const
  | cons p w ih =>
    have pw := hw p (List.mem_cons_self ..)
    have sub := fun q (hq : q ∈ w) => hw q (List.mem_cons_of_mem _ hq)
    cases n with
    | zero => exact p.apply_smooth op pw (ih sub _)
    | succ n => exact (Op.apply_smooth op pw (ih sub _)).add ((Op.frequency_smooth op pw hs).mul (ih sub _))

theorem above (w : List Op) (S u : TimePhase → ℝ) {n : ℕ} (h : w.length < n) :
    coeff w S u n = fun _ => 0 := by
  induction w generalizing n with
  | nil => cases n <;> simp_all [coeff]
  | cons p w ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at h
      funext z
      simp [coeff,ih (n := n+1) (by omega),ih (n := n) (by omega),Op.apply]

theorem leading (w : List Op) (S u : TimePhase → ℝ) :
    coeff w S u w.length = fun z => principal w S z * u z := by
  induction w with
  | nil => funext z; simp [coeff,OscillatoryWords.principal,symbol]
  | cons p w ih =>
    funext z
    simp only [List.length_cons,coeff,above w S u (Nat.lt_succ_self _),ih,Op.apply,fderiv_const,
      ContinuousLinearMap.zero_apply,Pi.zero_apply,mul_zero,add_zero,zero_add]
    change p.frequency S z * (principal w S z * u z) = (p.frequency S z * principal w S z) * u z
    ring

theorem subleading (p : Op) (w : List Op) (S u : TimePhase → ℝ) :
    coeff (p::w) S u w.length = transport (p::w) S u := by
  induction w generalizing p with
  | nil => funext z; simp [coeff,transport,OscillatoryWords.principal,symbol]
  | cons q w ih =>
    funext z
    change p.apply (coeff (q::w) S u (q::w).length) z + p.frequency S z * coeff (q::w) S u w.length z = _
    rw [leading,ih]
    rfl

private theorem packet_diff {z : TimePhase} (l : ℂ) {S u : TimePhase → ℝ}
    (hs : DifferentiableAt ℝ S z) (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (packet l S u) z :=
  (((Complex.ofRealCLM.differentiableAt.comp z hs).const_mul l).cexp).mul (Complex.ofRealCLM.differentiableAt.comp z hu)

private theorem operate_term (p : Op) {z : TimePhase} (l c : ℂ) {S u : TimePhase → ℝ}
    (hs : DifferentiableAt ℝ S z) (hu : DifferentiableAt ℝ u z) :
    operate p (fun y => c * packet l S u y) z = c * packet l S (p.apply u) z +
      c * l * packet l S (fun y => p.frequency S y * u y) z := by
  have ds := (Complex.ofRealCLM.hasFDerivAt.comp z hs.hasFDerivAt).const_mul l
  have da := Complex.ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt
  have d := ((ds.cexp.mul da).const_mul c).fderiv
  change fderiv ℝ (fun y => c * packet l S u y) z = _ at d
  unfold operate
  rw [d]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,packet,Op.apply,Complex.ofReal_add,Complex.ofReal_mul]
  rw [spatial_derivative S, dotProduct_comm (covector S z)]
  change _ = _ + c*l*(Complex.exp (l*(S z : ℂ)) * (((p.vector z ⬝ᵥ covector S z : ℝ):ℂ) * (u z : ℂ)))
  simp only [Function.comp_apply,Complex.ofRealCLM_apply]
  ring

private theorem shifted {n : ℕ} (A B : ℕ → ℂ) (h : A n = 0) :
    ∑ j ∈ Finset.range n, (A j + B j) =
      ∑ j ∈ Finset.range (n+1), (A j + (match j with | 0 => 0 | k+1 => B k)) := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_range_succ A,h,add_zero]
  congr 1
  rw [Finset.sum_range_succ']
  simp

/-- This is an equality for every complex parameter, with no asymptotic argument. -/
theorem exact_expansion {U : Set TimePhase} (op : IsOpen U) (w : List Op) (hw : ∀ p ∈ w, Op.SmoothOn p U)
    {S u : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U) (hu : ContDiffOn ℝ ord u U)
    (l : ℂ) : EqOn (word w (packet l S u))
      (fun z => ∑ j ∈ Finset.range (w.length+1), l^j * packet l S (coeff w S u j) z) U := by
  induction w with
  | nil => intro z _; simp [word,coeff]
  | cons p w ih =>
    have sub := fun q (hq : q ∈ w) => hw q (List.mem_cons_of_mem _ hq)
    intro z hz
    have at0 := op.mem_nhds hz
    have same : word w (packet l S u) =ᶠ[𝓝 z]
        (fun y => ∑ j ∈ Finset.range (w.length+1), l^j * packet l S (coeff w S u j) y) := by
      filter_upwards [at0] with y hy
      exact ih sub hy
    let A (j : ℕ) := l^j * packet l S (p.apply (coeff w S u j)) z
    let B (j : ℕ) := l^j * l * packet l S (fun y => p.frequency S y * coeff w S u j y) z
    have cs j := ((smooth_coeff op w sub hs hu j).contDiffAt at0).differentiableAt (by simp [ord])
    have ss := (hs.contDiffAt at0).differentiableAt (by simp [ord])
    have term (j : ℕ) := (packet_diff l ss (cs j)).const_mul (l^j)
    have split : word (p::w) (packet l S u) z = ∑ j ∈ Finset.range (w.length+1), (A j + B j) := by
      change (p.scalar z : ℂ) * word w (packet l S u) z +
        fderiv ℝ (word w (packet l S u)) z (spatial (p.vector z)) = _
      rw [same.self_of_nhds,same.fderiv_eq]
      simp only [fderiv_sum (fun j _ => term j),ContinuousLinearMap.sum_apply,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact operate_term p l (l^j) ss (cs j)
    have top : A (w.length+1) = 0 := by simp [A,above w S u (Nat.lt_succ_self _),Op.apply,packet]
    rw [split,shifted A B top]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => simp [A,coeff]
    | succ j =>
      simp only [A,B,coeff,packet,Complex.ofReal_add,Complex.ofReal_mul,pow_succ]
      ring

end
end Conformal49.OscillatoryExpansion
