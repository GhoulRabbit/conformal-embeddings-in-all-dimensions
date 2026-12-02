import Schlafli.PhysicalRightInverse
import Schlafli.ConcreteNewtonStageBallTail
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Schlafli.ActualReconstructionBounds
open Set Matrix MeasureTheory ThreeMovingPencil MovingEvolution MovingMetricIdentity ParameterVariation CauchyToMetric
noncomputable section

def scale (s : ℝ) (w : T → ℝ) (q : Six) (x : T) :=
  if q=Sum.inr 2 then -2*(1+s*w x) else 1

def coefficient (s : ℝ) (u : T → T) (v : T → N) (w : T → ℝ) (q r : Six) (x : T) :=
  scale s w q x * safeInv (pivot (actualJet s u v x)) q r

def slot (f : T → T) (H : T → J3) (r : Six) (x : T) :=
  inputs (f (MovingSection.coords x)) (MovingSection.jac (f ∘ MovingSection.coords) x) (H x) r

def correction (s : ℝ) (u : T → T) (v : T → N) (w : T → ℝ) (f : T → T)
    (H : T → J3) (q : Six) (x : T) := scale s w q x * state s u v f H x q

/-- Includes the actual conformal-factor increment in row inr 2. The input slots contain
the unknown, its first derivatives, and the metric datum; higher derivatives occur only
when differentiating the reconstruction. -/
theorem correction_eq (s : ℝ) (u : T → T) (v : T → N) (w : T → ℝ) (f : T → T)
    (H : T → J3) (q : Six) :
    correction s u v w f H q = fun x => ∑ r, coefficient s u v w q r x * slot f H r x := by
  funext x
  simp only [correction,coefficient,slot,state,recover,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

def jet (k : ℕ) (f : T → ℝ) (x : T) := ‖iteratedFDeriv ℝ k f x‖

private theorem within {k : ℕ} {f : T → ℝ} {Ω : Set T} (op : IsOpen Ω)
    (hf : ContDiffOn ℝ CauchyToMetric.Inf f Ω) {x : T} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k f Ω x = iteratedFDeriv ℝ k f x :=
  iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn
    ((hf.contDiffAt (op.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)) hx

private theorem jet_cont {k : ℕ} {f : T → ℝ} {Ω : Set T} (op : IsOpen Ω)
    (hf : ContDiffOn ℝ CauchyToMetric.Inf f Ω) : ContinuousOn (jet k f) Ω := by
  apply (hf.continuousOn_iteratedFDerivWithin (m:=k) (WithTop.coe_le_coe.mpr le_top) op.uniqueDiffOn).norm.congr
  intro x hx
  simp [jet,within op hf hx]

theorem matrix_leibniz (n : ℕ) (M X : Six → T → ℝ) {Ω : Set T} (op : IsOpen Ω)
    (hm : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (M r) Ω)
    (hu : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (X r) Ω) (x : T) (hx : x∈Ω) :
    jet n (fun y => ∑ r, M r y*X r y) x ≤
      ∑ r, ∑ l ∈ Finset.range (n+1), (n.choose l : ℝ)*jet l (M r) x*jet (n-l) (X r) x := by
  have nn (d : ℕ) : (d:WithTop ℕ∞) ≤ CauchyToMetric.Inf := WithTop.coe_le_coe.mpr le_top
  have cp r := (hm r).mul (hu r)
  have cs : ContDiffOn ℝ CauchyToMetric.Inf (fun y => ∑ r, M r y*X r y) Ω :=
    ContDiffOn.sum (fun r _ => cp r)
  rw [jet,← within op cs hx]
  rw [iteratedFDerivWithin_sum_apply op.uniqueDiffOn hx (fun r _ => ((cp r).of_le (nn n)) x hx)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro r _
  have h := norm_iteratedFDerivWithin_mul_le (hm r) (hu r) op.uniqueDiffOn hx (nn n)
  simpa only [jet,within op (hm r) hx,within op (hu r) hx] using h

theorem correction_leibniz (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (f : T→T)
    (H : T→J3) (q : Six) (n : ℕ) {Ω : Set T} (op : IsOpen Ω)
    (hm : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (coefficient s u v w q r) Ω)
    (hu : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (slot f H r) Ω) (x : T) (hx : x∈Ω) :
    jet n (correction s u v w f H q) x ≤ ∑ r, ∑ l ∈ Finset.range (n+1),
      (n.choose l : ℝ)*jet l (coefficient s u v w q r) x * jet (n-l) (slot f H r) x := by
  rw [correction_eq]; exact matrix_leibniz _ _ _ op hm hu x hx

def energy (μ : Measure T) (K : Set T) (n : ℕ) (g : T → ℝ) :=
  ∫ x in K, (jet n g x)^2 ∂μ

private theorem product_energy (μ : Measure T) [IsLocallyFiniteMeasure μ] {K : Set T}
    (hk : IsCompact K) (f g : T→ℝ) (fc : ContinuousOn f K) (gc : ContinuousOn g K)
    (c F G : ℝ) (fb : ∀ x∈K, |f x|≤F) (gb : ∀ x∈K, |g x|≤G) :
    (∫ x in K, (c*f x*g x)^2 ∂μ) ≤ c^2 *
      min (F^2 * ∫ x in K, (g x)^2 ∂μ) (G^2 * ∫ x in K, (f x)^2 ∂μ) := by
  have prod_le (p q : T→ℝ) (pc : ContinuousOn p K) (qc : ContinuousOn q K)
      (P : ℝ) (bound : ∀ x∈K, |p x| ≤ P) :
      (∫ x in K, (p x)^2*(q x)^2 ∂μ) ≤ P^2 * ∫ x in K, (q x)^2 ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (((pc.pow 2).mul (qc.pow 2)).integrableOn_compact hk)
      ((continuousOn_const.mul (qc.pow 2)).integrableOn_compact hk) hk.measurableSet
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (p x)) (bound x hx) 2
  simp only [mul_pow,mul_assoc,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_min (prod_le f g fc gc F fb)
  simpa only [mul_comm (g _) (f _),mul_comm ((g _)^2) ((f _)^2)] using prod_le g f gc fc G gb

/-- The high derivative may be kept in physical L² on either factor, independently
for each Leibniz term. The low factor enters through its uniform norm on the same K. -/
theorem matrix_energy (μ : Measure T) [IsLocallyFiniteMeasure μ] {K Ω : Set T}
    (hk : IsCompact K) (kop : K ⊆ Ω) (op : IsOpen Ω) (n : ℕ) (M X : Six → T → ℝ)
    (hm : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (M r) Ω) (hu : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (X r) Ω)
    (C V : Six → ℕ → ℝ)
    (cm : ∀ r l x, x∈K → jet l (M r) x ≤ C r l)
    (cv : ∀ r l x, x∈K → jet l (X r) x ≤ V r l) :
    energy μ K n (fun y => ∑ r, M r y * X r y) ≤
      (6*(n+1) : ℕ) * ∑ r, ∑ l ∈ Finset.range (n+1), (n.choose l : ℝ)^2 *
        min ((C r l)^2*energy μ K (n-l) (X r)) ((V r (n-l))^2*energy μ K l (M r)) := by
  let P := (Finset.univ : Finset Six) ×ˢ Finset.range (n+1)
  let term := fun (p : Six × ℕ) x => (n.choose p.2 : ℝ) * jet p.2 (M p.1) x * jet (n-p.2) (X p.1) x
  have tc (p : Six × ℕ) : ContinuousOn (term p) K :=
    (continuousOn_const.mul ((jet_cont op (hm p.1)).mono kop)).mul ((jet_cont op (hu p.1)).mono kop)
  have sc : ContDiffOn ℝ CauchyToMetric.Inf (fun y => ∑ r, M r y*X r y) Ω :=
    ContDiffOn.sum fun r _ => (hm r).mul (hu r)
  have pe (x : T) (hx : x ∈ K) :
      (jet n (fun y => ∑ r, M r y*X r y) x)^2 ≤ (P.card:ℝ) * ∑ p ∈ P, (term p x)^2 := by
    have s : jet n (fun y => ∑ r, M r y*X r y) x ≤ ∑ p∈P,term p x := by
      rw [Finset.sum_product]; exact matrix_leibniz n M X op hm hu x (kop hx)
    exact (pow_le_pow_left₀ (norm_nonneg _) s 2).trans (by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun p => term p x))
  have all := setIntegral_mono_on (((jet_cont op sc).mono kop).pow 2 |>.integrableOn_compact (μ:=μ) hk)
    ((continuousOn_const.mul (continuousOn_finset_sum P (fun p _ => (tc p).pow 2))).integrableOn_compact hk)
    hk.measurableSet pe
  rw [integral_const_mul,integral_finset_sum P (fun p _ => ((tc p).pow 2).integrableOn_compact hk)] at all
  have card : P.card = 6*(n+1) := by simp [P,ThreeMovingPencil.Six,ThreeMovingPencil.I]
  rw [card] at all
  apply all.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.sum_product]
  apply Finset.sum_le_sum; intro r _
  apply Finset.sum_le_sum; intro l _
  let p : Six × ℕ := (r,l)
  exact product_energy μ hk _ _ ((jet_cont op (hm p.1)).mono kop) ((jet_cont op (hu p.1)).mono kop)
    _ _ _ (fun x hx => by simpa only [jet,abs_of_nonneg (norm_nonneg _)] using cm p.1 p.2 x hx)
    (fun x hx => by simpa only [jet,abs_of_nonneg (norm_nonneg _)] using cv p.1 (n-p.2) x hx)

/-- Physical Hʲ on the Newton domain, with the true inverse matrix, scale factor,
and all six input slots. The large derivative is placed in L² term by term. -/
theorem correction_ballNorm (μ : Measure T) [IsLocallyFiniteMeasure μ] {K Ω : Set T}
    (hk : IsCompact K) (kop : K ⊆ Ω) (op : IsOpen Ω) (j : ℕ)
    (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (f : T→T) (H : T→J3) (q : Six)
    (hm : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (coefficient s u v w q r) Ω)
    (hu : ∀ r, ContDiffOn ℝ CauchyToMetric.Inf (slot f H r) Ω)
    (C V : Six → ℕ → ℝ)
    (cm : ∀ r l x, x∈K → jet l (coefficient s u v w q r) x ≤ C r l)
    (cv : ∀ r l x, x∈K → jet l (slot f H r) x ≤ V r l) :
    ConcreteNewtonStage.JetGrowth.ballNorm μ K j (correction s u v w f H q) ≤
      ∑ n ∈ Finset.range (j+1), Real.sqrt ((6*(n+1) : ℕ) * ∑ r, ∑ l ∈ Finset.range (n+1),
        (n.choose l : ℝ)^2 * min ((C r l)^2 * energy μ K (n-l) (slot f H r))
          ((V r (n-l))^2 * energy μ K l (coefficient s u v w q r))) := by
  rw [correction_eq]
  exact Finset.sum_le_sum fun n _ => Real.sqrt_le_sqrt (matrix_energy μ hk kop op n _ _ hm hu C V cm cv)

#print axioms matrix_energy
#print axioms correction_ballNorm
#print axioms correction_leibniz

private def read (j : I) : T →L[ℝ] ℝ := ContinuousLinearMap.proj j
private def readDeriv (j : I) : (T →L[ℝ] T) →L[ℝ] ℝ :=
  (read j).comp (ContinuousLinearMap.apply ℝ T (MovingSection.unitDir j))

private theorem contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hc : ∀ y, ‖L y‖ ≤ ‖y‖) (F : T → E) (n : ℕ) (x : T)
    (hf : ContDiffAt ℝ n F x) :
    jet n (L ∘ F) x ≤ ‖iteratedFDeriv ℝ n F x‖ := by
  have bound : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by simpa using hc)
  rw [jet,L.iteratedFDeriv_comp_left hf le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right bound (norm_nonneg _)).trans_eq (one_mul _))

theorem slot_left (f : T→T) (H : T→J3) (j : I) (n : ℕ) (x : T)
    (hf : ContDiffAt ℝ n (f ∘ MovingSection.coords) x) :
    jet n (slot f H (.inl j)) x ≤ ‖iteratedFDeriv ℝ n (f ∘ MovingSection.coords) x‖ :=
  contract (read j) (fun y => norm_le_pi_norm y j) _ n x hf

/-- Reconstructing loses precisely one derivative in the upper bound on the
Cauchy solution and none on the assigned tensor. The constants on both are one. -/
theorem slot_right (f : T→T) (H : T→J3) (j : I) (n : ℕ) (x : T)
    (hf : ContDiffAt ℝ (n+1 : ℕ) (f ∘ MovingSection.coords) x)
    (hh : ContDiffAt ℝ n (fun y => H y j j) x) :
    jet n (slot f H (.inr j)) x ≤ ‖iteratedFDeriv ℝ (n+1) (f ∘ MovingSection.coords) x‖ +
      jet n (fun y => H y j j) x := by
  let X := f ∘ MovingSection.coords
  let G := fun y => H y j j
  let D := readDeriv j ∘ fderiv ℝ X
  have reg : ContDiffAt ℝ n (fderiv ℝ X) x := hf.fderiv_right (by norm_cast)
  have hd : ContDiffAt ℝ n D x := (readDeriv j).contDiff.contDiffAt.comp x reg
  have unit : ‖MovingSection.unitDir j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases h : j=i <;> simp [MovingSection.unitDir,Matrix.one_apply,h]
  have co (y : T →L[ℝ] T) : ‖readDeriv j y‖ ≤ ‖y‖ := by
    apply (norm_le_pi_norm (y (MovingSection.unitDir j)) j).trans
    exact (y.le_opNorm _).trans ((mul_le_mul_of_nonneg_left unit (norm_nonneg _)).trans_eq (mul_one _))
  have d := contract (readDeriv j) co (fderiv ℝ X) n x reg
  rw [norm_iteratedFDeriv_fderiv] at d
  change ‖iteratedFDeriv ℝ n (D + -G) x‖ ≤ _
  have ng : ContDiffAt ℝ n (-G) x := hh.neg
  rw [iteratedFDeriv_add_apply hd ng, iteratedFDeriv_neg_apply]
  exact (norm_add_le _ _).trans (add_le_add d (norm_neg _).le)

#print axioms slot_right

/-- Extract each inverse-column coefficient by applying the actual moving-state
regularity theorem to a constant Cauchy datum selecting exactly that basis vector. -/
theorem coefficient_smooth {Ω : Set T} (op : IsOpen Ω)
    {s : ℝ} {u : T→T} {v : T→N} {w : T→ℝ}
    (hu : ContDiffOn ℝ CauchyToMetric.Inf u Ω) (hv : ContDiffOn ℝ CauchyToMetric.Inf v Ω)
    (hw : ContDiffOn ℝ CauchyToMetric.Inf w Ω)
    (hp : ∀ x∈Ω, 2 < (pivot (actualJet s u v x)).det) (q r : Six) :
    ContDiffOn ℝ CauchyToMetric.Inf (coefficient s u v w q r) Ω := by
  let f : T→T := fun _ j => if Sum.inl j=r then 1 else 0
  let H : T→J3 := fun _ j _ => -(if Sum.inr j=r then 1 else 0)
  have hf : ContDiffOn ℝ CauchyToMetric.Inf (f ∘ MovingSection.coords) Ω := contDiffOn_const
  have hH (i : I) : ContDiffOn ℝ CauchyToMetric.Inf (fun x => H x i i) Ω := contDiffOn_const
  have b := PhysicalRightInverse.smooth_state_on op hu hv hf hH hp q
  have ff : f ∘ MovingSection.coords = fun _ : T => (fun j => if Sum.inl j=r then 1 else 0) := rfl
  have ss (x : T) (p : Six) : slot f H p x = if p=r then 1 else 0 := by
    cases p with
    | inl i => rfl
    | inr i =>
      change (fderiv ℝ (f ∘ MovingSection.coords) x (MovingSection.unitDir i)) i-H x i i=_
      rw [ff,fderiv_const]
      simp [H]
  have recoverCol (x : T) : state s u v f H x q=safeInv (pivot (actualJet s u v x)) q r := by
    change (∑ p, safeInv (pivot (actualJet s u v x)) q p * slot f H p x)=_
    simp [ss]
  have sm : ContDiffOn ℝ CauchyToMetric.Inf (fun x => safeInv (pivot (actualJet s u v x)) q r) Ω :=
    b.congr (fun x _ => (recoverCol x).symm)
  apply ContDiffOn.mul _ sm
  unfold scale; split
  · exact contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hw))
  · exact contDiffOn_const

theorem slot_smooth {Ω : Set T} (op : IsOpen Ω) {f : T→T} {H : T→J3}
    (hf : ContDiffOn ℝ CauchyToMetric.Inf (f ∘ MovingSection.coords) Ω)
    (hH : ∀ j, ContDiffOn ℝ CauchyToMetric.Inf (fun x => H x j j) Ω) (r : Six) :
    ContDiffOn ℝ CauchyToMetric.Inf (slot f H r) Ω := by
  cases r with
  | inl j => exact (read j).contDiff.comp_contDiffOn hf
  | inr j => exact ((readDeriv j).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen op (m:=CauchyToMetric.Inf) (by simp [CauchyToMetric.Inf]))).sub (hH j)

#print axioms coefficient_smooth
end
end Schlafli.ActualReconstructionBounds
