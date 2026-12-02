import Schlafli.SpatialJetFourier
import Schlafli.SpatialJetGradient

namespace Schlafli.SpatialJetSmooth
open Set Filter PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitJets
open SpatialJetCalculus SpatialJetFourier SpatialJetGradient DifferentiatedGalerkinTame
open scoped ContDiff Topology
noncomputable section
abbrev P := ℝ × (ℝ × ℝ)
def region (a b : ℝ) : Set P := Ioo a b ×ˢ univ
def lift {a b : ℝ} (ab : a ≤ b) (u : Slab a b) (x : P) := slice ab u x.1 (dx x.2)
def smooth {a b : ℝ} (ab : a ≤ b) (n : WithTop ℕ∞) (U : Family a b) :=
  ∀ s, ContDiffOn ℝ n (lift ab (U s)) (region a b)

private theorem growth_bound (s : Word) (k : Mode) : ‖symbol s k‖ ≤ (2*Real.pi)^s.length*rho k^s.length := by
  have h (j : Fin 2) : ‖mult k j‖ ≤ (2*Real.pi)*rho k := by
    have one : |(k j:ℝ)| ≤ ∑ i : Fin 2, |(k i:ℝ)| :=
      Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (k i:ℝ)) (Finset.mem_univ j)
    have c : |(k j:ℝ)| ≤ rho k := by unfold rho; linarith
    simp only [mult,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_I,mul_one,← Complex.ofReal_intCast]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have nn : 0 ≤ rho k := by unfold rho; positivity
  induction s with
  | nil => simp [symbol]
  | cons j s ih =>
    rw [symbol,norm_mul,List.length_cons,pow_succ,pow_succ]
    exact (mul_le_mul (h j) ih (norm_nonneg _) (mul_nonneg (by positivity) nn)).trans_eq (by ring)

theorem time_step {a b : ℝ} (ab : a ≤ b) (U H : Family a b) (hU : Tower U) (hH : Tower H)
    (e : ∀ t ∈ Ioo a b, HasDerivAt (slice ab (U [])) (slice ab (H []) t) t)
    (s : Word) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (slice ab (U s)) (slice ab (H s) t) t := by
  obtain ⟨B,_,reg⟩ := uniform_pure ab H hH [] (s.length+3)
  obtain ⟨C,_,ini⟩ := uniform_pure ab U hU [] (s.length+3)
  have dc := PhysicalTimeMultipliers.time_derivative (slice ab (U [])) (slice ab (H []))
    (symbol s) s.length (by positivity : 0 ≤ (2*Real.pi)^s.length) (growth_bound s) e
    (fun r hr => reg r ⟨hr.1.le,hr.2.le⟩) ht (ini t ⟨ht.1.le,ht.2.le⟩) t ht
  rw [word_field ab H hH s t ⟨ht.1.le,ht.2.le⟩] at dc
  apply dc.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact (word_field ab U hU s y ⟨hy.1.le,hy.2.le⟩).symm

def differential (t x y : ℂ) : P →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).smulRight t +
    (grad2 x y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))

private theorem full {a b : ℝ} (ab : a ≤ b) (U H : Family a b) (hU : Tower U) (hH : Tower H)
    (e : ∀ t ∈ Ioo a b, HasDerivAt (slice ab (U [])) (slice ab (H []) t) t)
    (s : Word) (p : P) (hp : p ∈ region a b) :
    HasFDerivAt (lift ab (U s)) (differential (lift ab (H s) p)
      (lift ab (U (0::s)) p) (lift ab (U (1::s)) p)) p :=
  MixedSmoothEvolution.joint_derivative (slice ab (U s)) (slice ab (H s) p.1) dx _ _ _
    (time_step ab U H hU hH e s p.1 hp.1) (gradient U hU s (projIcc a b ab p.1) p.2) dx_cont.continuousAt

private theorem sm_diff {n : WithTop ℕ∞} {Ω : Set P} {t x y : P → ℂ}
    (ht : ContDiffOn ℝ n t Ω) (hx : ContDiffOn ℝ n x Ω) (hy : ContDiffOn ℝ n y Ω) :
    ContDiffOn ℝ n (fun p => differential (t p) (x p) (y p)) Ω := by
  have h1 := (ContinuousLinearMap.smulRightL ℝ P ℂ (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ))).contDiff.comp_contDiffOn ht
  have h2 := (ContinuousLinearMap.smulRightL ℝ (ℝ×ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn hx
  have h3 := (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn hy
  have h4 := h2.add (h3.clm_comp (contDiffOn_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)))
  exact h1.add (h4.clm_comp (contDiffOn_const (c:=ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))))

private theorem regular_product {a b : ℝ} (ab : a ≤ b) {n : WithTop ℕ∞} (F G : Family a b)
    (hF : smooth ab n F) (hG : smooth ab n G) : smooth ab n (product F G) := by
  intro s
  have aux (l : List (Word × Word)) : ContDiffOn ℝ n
      (lift ab (applyList l (fun p => F p.1*G p.2))) (region a b) := by
    induction l with
    | nil => exact contDiffOn_const
    | cons p l ih => exact ((hF p.1).mul (hG p.2)).add ih
  exact aux (splits s)

private theorem regular_rhs {a b : ℝ} (ab : a ≤ b) {n : WithTop ℕ∞}
    (A : Fin 2 → Comps → Comps → Family a b) (B : Comps → Comps → Family a b)
    (f U : Comps → Family a b) (aR : ∀ j i l, smooth ab n (A j i l))
    (bR : ∀ i l, smooth ab n (B i l)) (fR : ∀ i, smooth ab n (f i))
    (uR : ∀ i, smooth ab n (U i)) (i : Comps) : smooth ab n (rhs A B f U i) := by
  intro w
  have e (l : Comps) : ContDiffOn ℝ n
      (fun x => lift ab (product (B i l) (U l) w) x +
        (lift ab (product (A 0 i l) (shifted (U l) 0) w) x +
         lift ab (product (A 1 i l) (shifted (U l) 1) w) x)) (region a b) :=
    (regular_product ab _ _ (bR i l) (uR l) w).add
      ((regular_product ab _ _ (aR 0 i l) (fun s => uR l (s++[0])) w).add
       (regular_product ab _ _ (aR 1 i l) (fun s => uR l (s++[1])) w))
  have h := (ContDiffOn.sum (s:=Finset.univ) (fun l _ => e l)).add (fR i w)
  convert h using 1

/-- Genuine joint C-infinity of a classical torus solution with continuous spatial
jets at all orders. Only the equation for the original undifferentiated solution is assumed. -/
theorem joint_smooth {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Family a b)
    (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (aJ : ∀ j i l, Tower (A j i l)) (bJ : ∀ i l, Tower (B i l))
    (fJ : ∀ i, Tower (f i)) (uJ : ∀ i, Tower (U i))
    (aR : ∀ j i l, smooth ab ∞ (A j i l)) (bR : ∀ i l, smooth ab ∞ (B i l))
    (fR : ∀ i, smooth ab ∞ (f i))
    (eqn : ∀ i t, t ∈ Ioo a b → HasDerivAt (slice ab (U i []))
      (slice ab (SmoothGalerkinLimitSolution.Rhs (fun j i l => A j i l []) (fun i l => B i l [])
        (fun i => f i []) (fun i => U i []) (fun j i => U i [j]) i) t) t) :
    ∀ i, smooth ab ∞ (U i) := by
  let H := rhs A B f U
  have d (i s p) (hp : p ∈ region a b) := full ab (U i) (H i) (uJ i) (rhs_tower A B f U aJ bJ fJ uJ i)
    (fun t ht => by rw [show H i [] = _ from rhs_base A B f U i]; exact eqn i t ht) s p hp
  have levels (n : ℕ) : ∀ i, smooth ab n (U i) := by
    induction n with
    | zero => intro i s; exact contDiffOn_zero.mpr (fun x hx => (d i s x hx).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro i s
      have hR := regular_rhs ab (n:=(n:WithTop ℕ∞)) A B f U
        (fun j i l w => contDiffOn_infty.mp (aR j i l w) n)
        (fun i l w => contDiffOn_infty.mp (bR i l w) n) (fun i w => contDiffOn_infty.mp (fR i w) n) ih i s
      rw [show ((n+1 : ℕ):WithTop ℕ∞) = (n:WithTop ℕ∞)+1 by norm_num,
        contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (isOpen_Ioo.prod isOpen_univ).uniqueDiffOn]
      exact ⟨by simp,_,sm_diff hR (ih i (0::s)) (ih i (1::s)),fun p hp => (d i s p hp).hasFDerivWithinAt⟩
  exact fun i s => contDiffOn_infty.mpr (fun n => levels n i s)

#print axioms time_step
#print axioms joint_smooth
end
end Schlafli.SpatialJetSmooth
