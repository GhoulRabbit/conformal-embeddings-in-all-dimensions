import Schlafli.FourierSchur
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module

namespace Schlafli.FourierCoupling
noncomputable section
abbrev Freq := ℤ × ℤ
abbrev Channel := Fin 2 × Freq
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
def freq (j : Fin 2) (k : Freq) : ℝ := if j=0 then (k.1:ℝ) else (k.2:ℝ)
def size (b : Freq) : ℝ := |(b.1:ℝ)| + |(b.2:ℝ)|
private theorem freq_sub (j : Fin 2) (a b : Freq) : freq j (a-b) = freq j a-freq j b := by
  by_cases h : j=0 <;> simp [freq,h]
private theorem freq_le (j : Fin 2) (b : Freq) : |freq j b| ≤ size b := by
  by_cases h : j=0 <;> simp [freq,h,size,abs_nonneg]

/-- For real-space matrix coefficients this is precisely the Fourier
coefficient at b of the pointwise adjoint (minus b before taking adjoint). -/
def adjCoeff (A : Channel → Op E) (c : Channel) : Op E :=
  (ContinuousLinearMap.adjoint (A (c.1,-c.2)))

/-- Kernel for one term of (QL + L*Q)/i, before internal frequency
summation. The actual matrix coefficient of QL samples H at k+b. -/
def raw (A : Channel → Op E) (H : Freq → Freq → Op E) (c : Channel) (m k : Freq) :=
  let a := m-k-c.2
  freq c.1 k • ((H a (k+c.2)).comp (A c)) - freq c.1 m • ((adjCoeff A c).comp (H a k))

def principal (A : Channel → Op E) (H : Freq → Freq → Op E) (c : Channel) (m k : Freq) :=
  let a := m-k-c.2
  freq c.1 k • ((H a k).comp (A c) - (adjCoeff A c).comp (H a k))

def shifted (A : Channel → Op E) (H : Freq → Freq → Op E) (c : Channel) (m k : Freq) :=
  let a := m-k-c.2
  freq c.1 k • ((H a (k+c.2)-H a k).comp (A c)) -
    (freq c.1 a+freq c.1 c.2) • ((adjCoeff A c).comp (H a k))

private theorem split_entry (A : Channel → Op E) (H : Freq → Freq → Op E)
    (c : Channel) (m k : Freq) :
    raw A H c m k = principal A H c m k + shifted A H c m k := by
  simp only [raw,principal,shifted,freq_sub,ContinuousLinearMap.sub_comp,
    smul_sub,add_smul,sub_smul]
  abel

def kernel (C : Finset Channel) (A : Channel → Op E) (H : Freq → Freq → Op E) (m k : Freq) :
    Op E := Complex.I • ∑ c ∈ C, raw A H c m k

def qCell (H : Freq → Freq → Op E) (m k : Freq) := H (m-k) k
def lCell (A : Channel → Op E) (j : Fin 2) (m k : Freq) : Op E :=
  (Complex.I*(freq j k : ℂ)) • A (j,m-k)

/-- The entry actually composed from the zeroth-order Fourier matrix Q,
the first-order matrix L and its conjugate transpose. The two intermediate
frequencies k+b and m-b follow from the coefficient frequency b. -/
theorem composition_entry (C : Finset Channel) (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) :
    ∑ c ∈ C, ((qCell H m (k+c.2)).comp (lCell A c.1 (k+c.2) k) +
       (ContinuousLinearMap.adjoint (lCell A c.1 (m-c.2) m)).comp (qCell H (m-c.2) k)) =
    kernel C A H m k := by
  rw [kernel,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨j,b⟩ := c
  have hb : m-(k+b)=m-k-b := by abel
  have hc : m-b-k=m-k-b := by abel
  have hd : m-b-m = -b := by abel
  have he : k+b-k=b := by abel
  simp only [qCell,lCell,raw,adjCoeff,hb,hc,hd,he, map_smulₛₗ,
    map_mul,Complex.conj_I,Complex.conj_ofReal,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,smul_sub,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    ← mul_smul, neg_mul, neg_smul,ContinuousLinearMap.neg_comp]
  abel

/-- Only the summed principal coefficient has to cancel. Individual
spatial derivative directions or individual coefficient modes need not. -/
theorem cancellation (C : Finset Channel) (A : Channel → Op E) (H : Freq → Freq → Op E)
    (m k : Freq) (cancel : ∑ c ∈ C, principal A H c m k=0) :
    kernel C A H m k = Complex.I • ∑ c ∈ C, shifted A H c m k := by
  simp only [kernel, split_entry,Finset.sum_add_distrib,cancel,zero_add]

def mass (A : Channel → Op E) (c : Channel) :=
  size c.2 * ‖A c‖ + (1+size c.2)*‖adjCoeff A c‖

private theorem mass_nonneg (A : Channel → Op E) (c : Channel) : 0 ≤ mass A c := by
  unfold mass size; positivity

/-- Joint envelope for the symbol, one spatial frequency weight, and one
direction shift. In the geometric application a is the spatial Fourier
index of H, while k is its principal-symbol frequency. -/
structure Bounds (H : Freq → Freq → Op E) (v : Freq → ℝ) : Prop where
  value : ∀ a k, ‖H a k‖ ≤ v a
  spatial : ∀ j a k, |freq j a| *‖H a k‖ ≤ v a
  direction : ∀ j a k b, |freq j k| *‖H a (k+b)-H a k‖ ≤ v a*size b

private theorem shifted_estimate (A : Channel → Op E) (H : Freq → Freq → Op E)
    {v : Freq → ℝ} (hv : Bounds H v) (c : Channel) (m k : Freq) :
    ‖shifted A H c m k‖ ≤ mass A c * v (m-k-c.2) := by
  let a := m-k-c.2
  let b := c.2
  let j := c.1
  have sz : 0 ≤ size b := by unfold size; positivity
  have hfirst : ‖freq j k • ((H a (k+b)-H a k).comp (A c))‖ ≤ (v a*size b)*‖A c‖ := by
    rw [norm_smul (freq j k) ((H a (k+b)-H a k).comp (A c)),Real.norm_eq_abs]
    calc
      _ ≤ |freq j k| *(‖H a (k+b)-H a k‖*‖A c‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hv.direction _ _ _ _) (norm_nonneg _)
  have hsecond : ‖(freq j a+freq j b) • ((adjCoeff A c).comp (H a k))‖ ≤
      (v a+size b*v a)*‖adjCoeff A c‖ := by
    rw [norm_smul (freq j a+freq j b) ((adjCoeff A c).comp (H a k)),Real.norm_eq_abs]
    calc
      _ ≤ (|freq j a| + |freq j b|)*(‖adjCoeff A c‖*‖H a k‖) :=
        mul_le_mul (abs_add_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ = (|freq j a| *‖H a k‖+|freq j b| *‖H a k‖)*‖adjCoeff A c‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (hv.spatial j a k)
        (mul_le_mul (freq_le j b) (hv.value a k) (norm_nonneg _) sz)) (norm_nonneg _)
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (v a*size b)*‖A c‖+(v a+size b*v a)*‖adjCoeff A c‖ := add_le_add hfirst hsecond
    _ = _ := by dsimp [mass,a,b]; ring

def envelope (C : Finset Channel) (A : Channel → Op E) (v : Freq → ℝ) (d : Freq) :=
  ∑ c ∈ C, mass A c*v (d-c.2)

private theorem translate_sum {v : Freq → ℝ} (hs : Summable v) (b : Freq) :
    Summable (fun k => v (k-b)) :=
  hs.comp_injective (i := fun k => k-b) (fun _ _ h => sub_left_inj.mp h)

private theorem summable_envelope (C : Finset Channel) (A : Channel → Op E)
    {v : Freq → ℝ} (hs : Summable v) : Summable (envelope C A v) := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa [envelope] using (summable_zero : Summable (fun _ : Freq => (0:ℝ)))
  | insert c C hc ih =>
    change Summable (fun d => ∑ c ∈ insert c C, mass A c*v (d-c.2))
    simpa [envelope,Finset.sum_insert,hc] using ((translate_sum hs c.2).mul_left (mass A c)).add ih

theorem envelope_sum (C : Finset Channel) (A : Channel → Op E) {v : Freq → ℝ} (hs : Summable v) :
    ∑' d, envelope C A v d = (∑ c ∈ C, mass A c)*(∑' d, v d) := by
  unfold envelope
  rw [Summable.tsum_finsetSum (fun c _ => (translate_sum hs c.2).mul_left (mass A c)),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [tsum_mul_left]
  exact congrArg _ ((Equiv.subRight c.2).tsum_eq v)

theorem kernel_estimate (C : Finset Channel) (A : Channel → Op E) (H : Freq → Freq → Op E)
    {v : Freq → ℝ} (hv : Bounds H v) {m k : Freq} (cancel : ∑ c ∈ C, principal A H c m k=0) :
    ‖kernel C A H m k‖ ≤ envelope C A v (m-k) := by
  rw [cancellation C A H m k cancel,norm_smul Complex.I (∑ c ∈ C, shifted A H c m k),Complex.norm_I,one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => shifted_estimate A H hv c m k))

/-- Finite input and output mode windows S and T are independent. The
bound depends only on coefficient mass and the summable symbol envelope. -/
theorem coupled_l2 (C : Finset Channel) (A : Channel → Op E) (H : Freq → Freq → Op E)
    {v : Freq → ℝ} (hv : Bounds H v) (vs : Summable v)
    (S T : Finset Freq)
    (cancel : ∀ m ∈ T, ∀ k ∈ S, ∑ c ∈ C, principal A H c m k=0) (u : Freq → E) :
    ∑ m ∈ T, ‖∑ k ∈ S, kernel C A H m k (u k)‖^2 ≤
    ((∑ c ∈ C, mass A c)*(∑' d, v d))^2 * ∑ k ∈ S, ‖u k‖^2 := by
  have h := FourierSchur.truncated_l2 S T (envelope C A v) (fun d =>
    Finset.sum_nonneg fun c _ => mul_nonneg (mass_nonneg A c)
      ((norm_nonneg (H (d-c.2) 0)).trans (hv.value _ _))) (summable_envelope C A vs)
    (kernel C A H) (fun m hm k hk => kernel_estimate C A H hv (cancel m hm k hk)) u
  rwa [envelope_sum C A vs] at h

def fullKernel (A : Channel → Op E) (H : Freq → Freq → Op E) (m k : Freq) : Op E :=
  Complex.I • ∑' c, raw A H c m k

set_option maxHeartbeats 1400000 in
/-- Arbitrarily many coefficient modes are allowed. Only the physical
input and output windows are finite. Cancellation is imposed on the whole
convergent convolution, never on a truncation of the coefficients. -/
theorem infinite_coupled_l2 (A : Channel → Op E) (H : Freq → Freq → Op E)
    {v : Freq → ℝ} (hv : Bounds H v) (vs : Summable v) (asum : Summable (mass A))
    (S T : Finset Freq)
    (cancel : ∀ m ∈ T, ∀ k ∈ S, HasSum (fun c => principal A H c m k) 0)
    (u : Freq → E) :
    ∑ m ∈ T, ‖∑ k ∈ S, fullKernel A H m k (u k)‖^2 ≤
    ((∑' c, mass A c)*(∑' d, v d))^2 * ∑ k ∈ S, ‖u k‖^2 := by
  let W (c : Channel) (d : Freq) := mass A c*v (d-c.2)
  have pos (c : Channel) (d : Freq) : 0 ≤ W c d :=
    mul_nonneg (mass_nonneg A c) ((norm_nonneg (H (d-c.2) 0)).trans (hv.value _ _))
  have row (c : Channel) : (∑' d, W c d)=mass A c*(∑' a, v a) := by
    dsimp [W]
    rw [tsum_mul_left]
    exact congrArg _ ((Equiv.subRight c.2).tsum_eq v)
  have joint : Summable (Function.uncurry W) := by
    apply (summable_prod_of_nonneg (f:=Function.uncurry W) (fun p => pos p.1 p.2)).2
    constructor
    · intro c
      change Summable (fun d => mass A c*v (d-c.2))
      exact (translate_sum vs c.2).mul_left (mass A c)
    · change Summable (fun c => ∑' d, W c d)
      simp_rw [row]
      exact asum.mul_right _
  have col (d : Freq) : Summable (fun c => W c d) := joint.prod_symm.prod_factor d
  have hmass : (∑' d, ∑' c, W c d) = (∑' c, mass A c)*(∑' d, v d) := by
    rw [joint.tsum_comm]
    simp_rw [row]
    rw [tsum_mul_right]
  have h := FourierSchur.truncated_l2 S T (fun d => ∑' c, W c d)
    (fun d => tsum_nonneg (fun c => pos c d)) joint.prod_symm.prod
    (fullKernel A H) (fun m hm k hk => ?_) u
  · rwa [hmass] at h
  · have sub (c : Channel) : ‖shifted A H c m k‖ ≤ W c (m-k) := shifted_estimate A H hv c m k
    have ss : Summable (fun c => ‖shifted A H c m k‖) :=
      (col (m-k)).of_nonneg_of_le (fun _ => norm_nonneg _) sub
    have hp := cancel m hm k hk
    have sum := hp.add ss.of_norm.hasSum
    have rr : (∑' c, raw A H c m k) = ∑' c, shifted A H c m k := by
      simpa only [← split_entry,zero_add] using sum.tsum_eq
    rw [fullKernel,rr,norm_smul Complex.I (∑' c, shifted A H c m k),Complex.norm_I,one_mul]
    exact (norm_tsum_le_tsum_norm ss).trans (ss.tsum_le_tsum sub (col (m-k)))

#print axioms cancellation
#print axioms composition_entry
#print axioms kernel_estimate
#print axioms coupled_l2
#print axioms infinite_coupled_l2
end
end Schlafli.FourierCoupling
