import Schlafli.CauchyToMetric
import Schlafli.MovingMetricPair

set_option maxHeartbeats 3000000
set_option maxRecDepth 8700
namespace Schlafli.PhysicalRightInverse
open Matrix ThreeMovingPencil MovingEvolution ParameterVariation MovingMetricIdentity CauchyToMetric
noncomputable section
private theorem smooth_d_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : T → E} {D : Set T} (op : IsOpen D) (hF : ContDiffOn ℝ CauchyToMetric.Inf F D) (i : I) : ContDiffOn ℝ CauchyToMetric.Inf (d F i) D :=
  (hF.fderiv_of_isOpen op (m:=CauchyToMetric.Inf) (by simp [CauchyToMetric.Inf])).clm_apply contDiffOn_const

private theorem entries_on {m : ℕ} {g : T → Fin m → ℝ} {D : Set T} (hg : ContDiffOn ℝ CauchyToMetric.Inf g D) (i : Fin m) :
    ContDiffOn ℝ CauchyToMetric.Inf (fun x => g x i) D := ((ContinuousLinearMap.proj (R:=ℝ) i : (Fin m → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hg)


theorem smooth_state_on {s : ℝ} {u : T → T} {v : T → N} {f : T → T} {H : T → J3} {D : Set T}
    (op : IsOpen D) (hu : ContDiffOn ℝ CauchyToMetric.Inf u D) (hv : ContDiffOn ℝ CauchyToMetric.Inf v D) (fx : ContDiffOn ℝ CauchyToMetric.Inf (f ∘ MovingSection.coords) D)
    (hH : ∀ i, ContDiffOn ℝ CauchyToMetric.Inf (fun x => H x i i) D)
    (hp : ∀ x ∈ D, 2 < (pivot (actualJet s u v x)).det) (q : Six) :
    ContDiffOn ℝ CauchyToMetric.Inf (fun x => state s u v f H x q) D := by

  unfold state
  refine MovingSection.recover_on (fun x => actualJet s u v x) (f ∘ MovingSection.coords) (MovingSection.jac (f ∘ MovingSection.coords)) H (n:=CauchyToMetric.Inf) (Ω:=D) (show ContDiffOn ℝ CauchyToMetric.Inf (fun _ : T => s) D from contDiffOn_const) ?_ ?_ ?_ ?_ hH ?_ q
  · intro a p k; fin_cases a
    · exact entries_on (smooth_d_on op hu p) k
    · fin_cases k
      · exact entries_on (smooth_d_on op hv p) 0
      · exact entries_on (smooth_d_on op hv p) 1
      · exact contDiffOn_const
  · intro a p j k; fin_cases a
    · exact entries_on (smooth_d_on op (smooth_d_on op hu j) p) k
    · fin_cases k
      · exact entries_on (smooth_d_on op (smooth_d_on op hv j) p) 0
      · exact entries_on (smooth_d_on op (smooth_d_on op hv j) p) 1
      · exact entries_on (smooth_d_on op (smooth_d_on op hv j) p) 1
  · intro i; exact entries_on fx i
  · intro i; exact entries_on (smooth_d_on op fx i) i
  · dsimp only; exact hp


/-- Convert any symmetric target tensor to the six normalized data used in
the linearized geometric Cauchy equation. -/
def datum (s : ℝ) (w : T → ℝ) (e : T → J3) (x : T) (i j : I) : ℝ :=
  e x i j / (2*(1+s*w x))

/-- A smooth solution of the three-component reduced Cauchy equation for a
prescribed tensor gives a smooth actual correction solving the original
linearized metric equation for all tangent vectors. No differentiability
assumption on the reconstructed correction is needed. -/
theorem solve_metric_on {s : ℝ} {u : T → T} {v : T → N} {f : T → T} {w : T → ℝ}
    {e : T → J3} {D W : Set T} (op : IsOpen D) (opW : IsOpen W) (mapD : Set.MapsTo (fun x => MovingSection.coords x) D W)
    (hu : ContDiffOn ℝ CauchyToMetric.Inf u D) (hv : ContDiffOn ℝ CauchyToMetric.Inf v D)
    (hf : ContDiffOn ℝ CauchyToMetric.Inf f W) (hw : ContDiffOn ℝ CauchyToMetric.Inf w D)
    (he : ∀ i j, ContDiffOn ℝ CauchyToMetric.Inf (fun x => e x i j) D)
    (es : ∀ x ∈ D, ∀ i j, e x i j = e x j i)
    (ha : ∀ x ∈ D, 0 < 1+s*w x)
    (hp : ∀ x ∈ D, 2 < (pivot (actualJet s u v x)).det)
    (ht : ∀ x ∈ D, 4 < (time (actualJet s u v x)).det)
    (ev : ∀ x ∈ D, let z := actualJet s u v x; let Y := MovingSection.jac f (MovingSection.coords x)
      Y 0 = ThreeMovingPencil.normalized z (1,0) *ᵥ Y 1 + ThreeMovingPencil.normalized z (0,1) *ᵥ Y 2 +
        safeInv (time z) *ᵥ force z (f (MovingSection.coords x)) (datum s w e x)) :
    let b := state s u v f (datum s w e)
    (∀ i, ContDiffOn ℝ CauchyToMetric.Inf (fun x => b x i) D) ∧
    ∀ x ∈ D, ∀ p q : T,
    HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
      (fun y => u y+t • hor (b y)) (fun y => v y+t • vert (b y))
      (fun y => w y+t*(-2*(1+s*w y)*b y (.inr 2))) x p q)
      (∑ i, ∑ j, e x i j * p i * q j) 0 := by
  dsimp only
  let b := state s u v f (datum s w e)
  have divSmooth (i : I) : ContDiffOn ℝ CauchyToMetric.Inf (fun x => datum s w e x i i) D :=
    (he i i).div (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hw)))
      (fun x hx => mul_ne_zero (by norm_num) (ha x hx).ne')
  let X := f ∘ MovingSection.coords
  have fx : ContDiffOn ℝ CauchyToMetric.Inf X D := hf.comp MovingSection.coords.contDiff.contDiffOn mapD
  have hs (i : Six) : ContDiffOn ℝ CauchyToMetric.Inf (fun x => b x i) D :=
    smooth_state_on op hu hv fx divSmooth hp i
  refine ⟨hs, ?_⟩
  intro x hx p q
  have hd (i : Six) : DifferentiableAt ℝ (fun y => b y i) x :=
    ((hs i).differentiableOn (by simp [CauchyToMetric.Inf]) x hx).differentiableAt (op.mem_nhds hx)
  have hA : DifferentiableAt ℝ (fun y => hor (b y)) x :=
    differentiableAt_pi.mpr fun i => hd (.inl i)
  have hB : DifferentiableAt ℝ (fun y => vert (b y)) x := by
    apply differentiableAt_pi.mpr; intro i; fin_cases i
    · exact hd (.inr 0)
    · exact hd (.inr 1)
  have ux := hu.contDiffAt (op.mem_nhds hx)
  have vx := hv.contDiffAt (op.mem_nhds hx)
  have oneInf : (1 : WithTop ℕ∞) ≤ CauchyToMetric.Inf := by simp [CauchyToMetric.Inf]
  have twoInf : (2 : WithTop ℕ∞) ≤ CauchyToMetric.Inf := WithTop.coe_le_coe.mpr le_top
  apply MovingMetricPair.all_directions (ux.differentiableAt oneInf) (vx.differentiableAt oneInf)
    hA hB (e x) (es x hx) _ p q
  intro i j hij
  have rows (y : T) (hy : y ∈ D) :
      pivot (actualJet s u v y) *ᵥ b y = inputs (X y) (MovingMetricIdentity.jac X y) (datum s w e y) ∧
      remaining (actualJet s u v y) *ᵥ b y = (1/2:ℝ) • off3 (MovingMetricIdentity.jac X y) -
        normalOff (datum s w e y) := by
    have jac_eq : MovingMetricIdentity.jac X y = MovingSection.jac X y := by
      ext k l
      have gg := ((fx.contDiffAt (op.mem_nhds hy)).differentiableAt oneInf).hasFDerivAt
      have hh := (hasFDerivAt_apply (𝕜:=ℝ) l (X y)).comp y gg
      exact congrArg (fun L : T →L[ℝ] ℝ => L (basis k)) hh.fderiv
    rw [jac_eq]
    exact MovingSection.physical_rows _ _ _ _ ((hf.contDiffAt (opW.mem_nhds (mapD hy))).differentiableAt oneInf)
      (hp y hy) (ht y hy) (ev y hy)
  have pp : ∀ᶠ y in nhds x, pivot (actualJet s u v y) *ᵥ
      pack (hor (b y)) (vert (b y)) (b y (.inr 2)) =
        inputs (X y) (MovingMetricIdentity.jac X y) (datum s w e y) := by
    filter_upwards [op.mem_nhds hx] with y hy
    rw [pack_split]; exact (rows y hy).1
  have rr : remaining (actualJet s u v x) *ᵥ pack (hor (b x)) (vert (b x)) (b x (.inr 2)) =
      (1/2:ℝ) • off3 (MovingMetricIdentity.jac X x) - normalOff (datum s w e x) := by
    rw [pack_split]; exact (rows x hx).2
  have h := six_entries (ux.of_le twoInf) (vx.of_le twoInf) hA hB X w
    (fun y => b y (.inr 2)) (datum s w e) pp rr i j hij
  have fac : 2*(1+s*w x)*datum s w e x i j = e x i j := by
    unfold datum
    field_simp [(ha x hx).ne']
  rwa [fac] at h

theorem solve_metric {s : ℝ} {u : T → T} {v : T → N} {f : T → T} {w : T → ℝ}
    {e : T → J3} {D : Set T} (op : IsOpen D)
    (hu : ContDiff ℝ CauchyToMetric.Inf u) (hv : ContDiff ℝ CauchyToMetric.Inf v)
    (hf : ContDiff ℝ CauchyToMetric.Inf f) (hw : ContDiffOn ℝ CauchyToMetric.Inf w D)
    (he : ∀ i j, ContDiffOn ℝ CauchyToMetric.Inf (fun x => e x i j) D)
    (es : ∀ x ∈ D, ∀ i j, e x i j = e x j i)
    (ha : ∀ x ∈ D, 0 < 1+s*w x)
    (hp : ∀ x ∈ D, 2 < (pivot (actualJet s u v x)).det)
    (ht : ∀ x ∈ D, 4 < (time (actualJet s u v x)).det)
    (ev : ∀ x ∈ D, let z := actualJet s u v x; let Y := MovingSection.jac f (MovingSection.coords x)
      Y 0 = ThreeMovingPencil.normalized z (1,0) *ᵥ Y 1 + ThreeMovingPencil.normalized z (0,1) *ᵥ Y 2 +
        safeInv (time z) *ᵥ force z (f (MovingSection.coords x)) (datum s w e x)) :
    let b := state s u v f (datum s w e)
    (∀ i, ContDiffOn ℝ CauchyToMetric.Inf (fun x => b x i) D) ∧
    ∀ x ∈ D, ∀ p q : T,
    HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
      (fun y => u y+t • hor (b y)) (fun y => v y+t • vert (b y))
      (fun y => w y+t*(-2*(1+s*w y)*b y (.inr 2))) x p q)
      (∑ i, ∑ j, e x i j * p i * q j) 0 := by
  apply solve_metric_on (W:=Set.univ) op isOpen_univ (fun _ _ => Set.mem_univ _)
    hu.contDiffOn hv.contDiffOn hf.contDiffOn hw he es ha hp ht ev

#print axioms smooth_state_on
#print axioms solve_metric_on
#print axioms solve_metric
end
end Schlafli.PhysicalRightInverse
