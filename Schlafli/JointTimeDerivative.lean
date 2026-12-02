import Schlafli.GeometricTimeEnergy

namespace Schlafli.JointTimeDerivative
open Set MeasureTheory GeometricTimeEnergy
noncomputable section

/-- Passing from a pointwise time derivative to a derivative in the uniform
norm on a spatial square. This also controls the two endpoints of a closed
time window. Only joint continuity of the physical time derivative is used. -/
theorem square {a b : ℝ} (f g : ℝ → ℝ → ℝ → ℂ)
    (hf : ∀ r, Continuous (f r).uncurry)
    (hg : Continuous (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 p.2.2))
    (d : ∀ t ∈ Icc a b, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => f r x y) (g t x y) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    let gc := fun r => hg.comp (continuous_const (y:=r) |>.prodMk continuous_id)
    HasDerivWithinAt (fun r => onSquare (f r) (hf r)) (onSquare (g t) (gc t)) (Icc a b) t := by
  let gc (r : ℝ) : Continuous (g r).uncurry := hg.comp (continuous_const.prodMk continuous_id)
  let G (r : ℝ) : BoxField := onSquare (g r) (gc r)
  let F (r : ℝ) : BoxField := onSquare (f r) (hf r)
  have CG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G
    (hg.comp (continuous_fst.prodMk ((continuous_subtype_val.prodMap continuous_subtype_val).comp continuous_snd)))
  have cg (y : Segment × Segment) : Continuous (fun r : ℝ => G r y) :=
    (ContinuousMap.evalCLM ℝ y : BoxField →L[ℝ] ℂ).continuous.comp CG
  have integral (r : ℝ) (hr : r ∈ Icc a b) : F r = F a + ∫ s in a..r, G s := by
    ext y
    let e : BoxField →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ y
    have sub : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
    have der (s : ℝ) (hs : s ∈ Icc a r) : HasDerivWithinAt
        (fun s => f s y.1 y.2) (g s y.1 y.2) (Icc a r) s :=
      (d s (sub hs) y.1 y.1.2 y.2 y.2.2).mono sub
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
      (fun s hs => (der s hs).continuousWithinAt)
      (fun s hs => (der s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨hs.1.le,hs.2⟩)) ((cg y).intervalIntegrable a r)
    change f r y.1 y.2 = f a y.1 y.2 + e (∫ s in a..r, G s)
    rw [← e.intervalIntegral_comp_comm (CG.intervalIntegrable a r)]
    have hh : (∫ s in a..r,e (G s)) = f r y.1 y.2 - f a y.1 y.2 := h
    rw [hh]; abel
  have prim := intervalIntegral.integral_hasDerivAt_right (CG.intervalIntegrable a t)
    CG.aestronglyMeasurable.stronglyMeasurableAtFilter (CG.continuousAt (x:=t))
  exact (prim.const_add (F a)).hasDerivWithinAt.congr_of_mem integral ht

#print axioms square
end
end Schlafli.JointTimeDerivative