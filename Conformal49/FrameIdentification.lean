import Conformal49.FullTransportFrame

/-! Identification of every normalized fundamental frame on the full
strip. This applies to the same frame already used by the exact solver. -/
namespace Conformal49.FrameIdentification
open Set Filter FundamentalTransport VolterraSegments FullTransportFrame
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

theorem on_strip {Ω : Set (ℝ × P)} {p₀ : P} {C : ℝ × P → End V} (a : Frame Ω C p₀)
    (sc : ContDiffOn ℝ ∞ C a.strip) :
    EqOn a.F (LinearFlowStrip.endpoint (leftAction C) (fun _ => 1)) a.strip ∧
    EqOn (fun z => Ring.inverse (a.F z)) (LinearFlowStrip.endpoint (rightAction C) (fun _ => 1)) a.strip := by
  let J := LinearFlowStrip.endpoint (rightAction C) (fun _ => 1)
  let D : End V →L[ℝ] End (End V) := (ContinuousLinearMap.mul ℝ (End V)).flip
  have md : ContDiff ℝ ∞ D := D.contDiff
  have sc' : ContDiffOn ℝ ∞ C (domain a.T a.B) := sc
  have sr : ContDiffOn ℝ ∞ (rightAction C) (domain a.T a.B) := by
    change ContDiffOn ℝ ∞ (fun z => -D (C z)) (domain a.T a.B)
    exact (md.comp_contDiffOn sc').neg
  have hj (z : ℝ × P) (hz : z ∈ a.strip) : J z * a.F z = 1 := by
    have deriv (s : ℝ) (hs : s ∈ Ioo (-a.T) a.T) : HasDerivAt (fun t => J (t,z.2) * a.F (t,z.2)) 0 s := by
      have hit : (s,z.2) ∈ domain a.T a.B := ⟨hs,hz.2⟩
      have dJ : HasDerivAt (fun t => J (t,z.2)) (-(J (s,z.2) * C (s,z.2))) s :=
        LinearFlowStrip.evolves a.openB sr (contDiffOn_const (c := (1:End V))) hit
      apply (dJ.mul (a.time s hs z.2 hz.2)).congr_deriv
      simp only [neg_mul,mul_assoc,neg_add_cancel]
    have atZero : (0:ℝ) ∈ Ioo (-a.T) a.T := ⟨neg_lt_zero.mpr a.positive,a.positive⟩
    have fixed := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (deriv t ht).differentiableAt.differentiableWithinAt) (fun t ht => (deriv t ht).deriv) hz.1 atZero
    have j0 : J (0,z.2) = 1 := LinearFlowStrip.initial (rightAction C) (fun _ => (1:End V)) z.2 
    simpa only [j0,a.initial z.2 hz.2,one_mul] using fixed
  obtain ⟨v,vt,vb,vf,vj⟩ := realizes_endpoints (Ω := Ω) (p₀ := p₀) (B := a.B) (T := a.T) (C := C) a.positive a.openB a.center a.inside sc
  constructor
  · intro z hz
    have hit : z ∈ v.strip := by simpa only [Frame.strip,vt,vb] using hz
    have right_inv : v.F z * J z = 1 := by
      have inv : Ring.inverse (v.F z) = J z := vj hz
      rw [← inv]
      exact Ring.mul_inverse_cancel _ (v.invertible _ hit)
    calc
      a.F z = (v.F z * J z) * a.F z := by rw [right_inv,one_mul]
      _ = v.F z := by rw [mul_assoc,hj z hz,mul_one]
      _ = _ := congrFun vf z
  · intro z hz
    change Ring.inverse (a.F z) = J z
    calc
      _ = (J z * a.F z) * Ring.inverse (a.F z) := by rw [hj z hz,one_mul]
      _ = _ := by rw [mul_assoc,Ring.mul_inverse_cancel _ (a.invertible _ hz),mul_one]
end
end Conformal49.FrameIdentification
