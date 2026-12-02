import Schlafli.ChartDirectionEstimate
import Schlafli.PeriodicBallChart

namespace Schlafli.FourierChartJets
open ChartDirectionEstimate FourierRawJetBounds MovingCoefficientJetGuard MovingMixedCoefficient ThreeMovingPencil
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def axis (f : Cyl → E) (d p : Cyl) (s : Fin 5) := iteratedFDeriv ℝ s.val f p (fun _ => d)
def both (f : Cyl → Jet) (d p : Cyl) (s : Fin 5) : MixedRaw := (axis f d p s,axis (timePart f) d p s)
def lift (Z : RawField) (p : Cyl) := Z p.1 (p.2.1,p.2.2)
def pack (f : NewtonPhysicalBounds.P → Jet) : RawField := fun t q =>
  f (PeriodicBallChart.physical (t,PhysicalCoefficientBridge.spaceEquiv.symm q))
def φ (p : Cyl) := PeriodicBallChart.physical (GlobalPeriodicInput.chart p)

theorem lift_pack (f : NewtonPhysicalBounds.P → Jet) : lift (pack f)=f ∘ φ := by
  funext p; rfl

theorem axis_cont (f : Cyl → E) (hf : ContDiff ℝ ∞ f) (d : Cyl) : Continuous (axis f d) :=
  continuous_pi (fun s => (ContinuousMultilinearMap.apply ℝ _ E (fun _ : Fin s.val => d)).continuous.comp
    (hf.continuous_iteratedFDeriv (finite_le _)))

theorem both_cont (f : Cyl → Jet) (hf : ContDiff ℝ ∞ f) (d : Cyl) : Continuous (both f d) :=
  continuous_pi (fun s => ((continuous_apply s).comp (axis_cont _ hf d)).prodMk
    ((continuous_apply s).comp (axis_cont _ (time_smooth _ hf) d)))

theorem axis_zero (f : Cyl → E) (d p : Cyl) : axis f d p 0 = f p := by simp [axis]
theorem both_zero (f : Cyl → Jet) (d p : Cyl) : (both f d p 0).1 = f p := axis_zero _ _ _

private theorem clm_axis (L : E →L[ℝ] F) (f : Cyl → E) (hf : ContDiff ℝ ∞ f) (d p : Cyl) (s : Fin 5) :
    axis (L ∘ f) d p s = L (axis f d p s) := by
  unfold axis; rw [L.iteratedFDeriv_comp_left hf.contDiffAt (finite_le _ )]; rfl

theorem x_eq (Z : RawField) (h : rawSmooth Z) (p : Cyl) : xJet Z p.1 p.2.1 p.2.2=axis (lift Z) xaxis p := by
  funext s; exact along_line (lift Z) h _ xaxis (xl p.1 p.2.2) _ p.2.1
theorem y_eq (Z : RawField) (h : rawSmooth Z) (p : Cyl) : yJet Z p.1 p.2.1 p.2.2=axis (lift Z) yaxis p := by
  funext s; exact along_line (lift Z) h _ yaxis (yl p.1 p.2.1) _ p.2.2

private theorem pair_lift (Z : RawField) (h : rawSmooth Z) (p : Cyl) :
    pairRaw Z p.1 p.2.1 p.2.2 = (lift Z p,timePart (lift Z) p) := Prod.ext rfl (time_eq _ h _)

private theorem pair_axis (f : Cyl → Jet) (h : ContDiff ℝ ∞ f) (d p : Cyl) (s : Fin 5) :
    axis (fun q => (f q,timePart f q)) d p s=both f d p s := by
  let F := fun q => (f q,timePart f q)
  have hf : ContDiff ℝ ∞ F := h.prodMk (time_smooth _ h)
  exact Prod.ext (clm_axis (ContinuousLinearMap.fst ℝ Jet Jet) F hf d p s).symm
    (clm_axis (ContinuousLinearMap.snd ℝ Jet Jet) F hf d p s).symm

theorem mixed_x (Z : RawField) (h : rawSmooth Z) (p : Cyl) :
    spatial 4 (fun r => pairRaw Z p.1 r p.2.2) p.2.1=both (lift Z) xaxis p := by
  funext s
  have eq := funext (fun r => pair_lift Z h (p.1,r,p.2.2))
  unfold spatial; rw [eq]
  exact (along_line (fun q => (lift Z q,timePart (lift Z) q)) (h.prodMk (time_smooth _ h))
    _ xaxis (xl p.1 p.2.2) s.val p.2.1).trans (pair_axis _ h _ _ _)
theorem mixed_y (Z : RawField) (h : rawSmooth Z) (p : Cyl) :
    spatial 4 (fun r => pairRaw Z p.1 p.2.1 r) p.2.2=both (lift Z) yaxis p := by
  funext s
  have eq := funext (fun r => pair_lift Z h (p.1,p.2.1,r))
  unfold spatial; rw [eq]
  exact (along_line (fun q => (lift Z q,timePart (lift Z) q)) (h.prodMk (time_smooth _ h))
    _ yaxis (yl p.1 p.2.1) s.val p.2.2).trans (pair_axis _ h _ _ _)

theorem axis_add (f g : Cyl → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (d p : Cyl) :
    axis (f+g) d p=axis f d p+axis g d p := by
  funext s
  simp only [axis,iteratedFDeriv_add_apply (hf.of_le (finite_le _)).contDiffAt (hg.of_le (finite_le _)).contDiffAt,
    ContinuousMultilinearMap.add_apply,Pi.add_apply]

theorem both_add (f g : Cyl → Jet) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (d p : Cyl) :
    both (f+g) d p=both f d p+both g d p := by
  have t : timePart (f+g)=timePart f+timePart g := by
    funext q; change fderiv ℝ (fun q => f q+g q) q taxis=_
    rw [fderiv_add (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]; rfl
  funext s; unfold both; rw [axis_add f g hf hg,t,axis_add _ _ (time_smooth _ hf) (time_smooth _ hg)]; rfl

private theorem val_bound (f : Cyl → E) (d p : Cyl) (hd : ‖d‖ ≤ 1) (s : Fin 5) :
    ‖axis f d p s‖ ≤ ‖iteratedFDeriv ℝ s.val f p‖ := by
  simpa [axis] using (iteratedFDeriv ℝ s.val f p).le_opNorm_mul_prod_of_le (m:=fun _ => d)
    (b:=fun _ => 1) (fun _ => hd)

theorem jet_bounds (f : Cyl → Jet) (hf : ContDiff ℝ ∞ f) (d p : Cyl) (hd : ‖d‖ ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (b : ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f p‖ ≤ C) : ‖axis f d p‖ ≤ C ∧ ‖both f d p‖ ≤ C := by
  have first (s : Fin 5) := (val_bound f d p hd s).trans (b s.val (by omega))
  refine ⟨(pi_norm_le_iff_of_nonneg hc).mpr first,(pi_norm_le_iff_of_nonneg hc).mpr ?_⟩
  intro s
  rw [both,Prod.norm_def]
  exact max_le (first s) ((val_bound _ d p hd s).trans ((time_bound _ hf p s.val).trans (b _ (by omega))))

#print axioms mixed_x
#print axioms jet_bounds
end
end Schlafli.FourierChartJets
