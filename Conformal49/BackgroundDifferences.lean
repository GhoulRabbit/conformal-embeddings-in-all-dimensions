import Conformal49.ReferenceJetControl

/-! The fourth-data neighborhood can be tested in the ordinary finite
derivative seminorm of the difference from the reference embedding. -/
namespace Conformal49.BackgroundDifferences
open Set Filter Schlafli.FourDimReconstruction PhysicalJetBounds ReferenceNeighborhood ReferenceFlow
open FieldJetBounds (fourthData)
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 700000
variable {U : Set E} {G A : E → W}

private theorem sub_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g u : E → V}
    (uo : IsOpen U) (sf : ContDiffOn ℝ ord f U) (sg : ContDiffOn ℝ ord g U)
    (eqn : EqOn u (f-g) U) {x : E} (hx : x ∈ U) :
    fderiv ℝ u x = fderiv ℝ f x - fderiv ℝ g x := by
  have near : u =ᶠ[𝓝 x] f-g := by filter_upwards [uo.mem_nhds hx] with y hy using eqn hy
  exact near.fderiv_eq.trans (fderiv_sub ((sf.contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp [ord]))
    ((sg.contDiffAt (uo.mem_nhds hx)).differentiableAt (by simp [ord])))

theorem second_sub (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U) (sa : ContDiffOn ℝ ord A U) :
    EqOn (jet (G-A)) (jet G - jet A) U := by
  have first (j : Fin 4) : EqOn (directional (G-A) j) (directional G j - directional A j) U := by
    intro x hx
    have e := sub_derivative (u := G-A) uo sg sa (fun _ _ => rfl) hx
    exact congrArg (fun L : E →L[ℝ] W => L (axis j)) e
  intro x hx
  refine Prod.ext (funext fun j => first j hx) (funext fun i => funext fun j => ?_)
  exact congrArg (fun L : E →L[ℝ] W => L (axis j)) (sub_derivative uo
    (Schlafli.DirectionalJetWords.dir_smooth uo sg _) (Schlafli.DirectionalJetWords.dir_smooth uo sa _) (first i) hx)

theorem third_sub (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U) (sa : ContDiffOn ℝ ord A U) :
    EqOn (thirdJet (G-A)) (thirdJet G - thirdJet A) U := by
  intro x hx
  have eqn := second_sub uo sg sa
  exact Prod.ext (eqn hx) (sub_derivative uo (jet_smooth uo sg) (jet_smooth uo sa) eqn hx)

theorem fourth_distance (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U) (sa : ContDiffOn ℝ ord A U)
    {M : ℝ} (mn : 0 ≤ M) (bound : JetsOn U (G-A) 4 M) {x : E} (hx : x ∈ U) :
    dist (fourthData G x) (fourthData A x) ≤ M := by
  have three := ReferenceJetControl.third uo (sg.sub sa) 1 mn bound
  have low := three 0 (by decide) x hx
  have high := FiniteJetTuples.derivative 0 three 0 le_rfl x hx
  rw [norm_iteratedFDeriv_zero] at low high
  have eqn := third_sub uo sg sa
  have st {f : E → W} (sf : ContDiffOn ℝ ord f U) : ContDiffOn ℝ ord (thirdJet f) U :=
    fun q hq => (FieldJetBounds.third_smooth uo sf hq).contDiffWithinAt
  have der := sub_derivative uo (st sg) (st sa) eqn hx
  change max (dist (thirdJet G x) (thirdJet A x))
    (dist ‖fderiv ℝ (thirdJet G) x‖ ‖fderiv ℝ (thirdJet A) x‖) ≤ M
  rw [dist_eq_norm,Real.dist_eq]
  apply max_le
  · have val : thirdJet (G-A) x = thirdJet G x - thirdJet A x := eqn hx
    exact val ▸ low
  · exact (abs_norm_sub_norm_le _ _).trans (der ▸ high)

theorem add_reference {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set V} (so : IsOpen S) {f g : V → Z} (sf : ContDiffOn ℝ ord f S) (sg : ContDiffOn ℝ ord g S)
    {n : ℕ} {M N : ℝ} (diff : JetsOn S (f-g) n M) (base : JetsOn S g n N) : JetsOn S f n (M+N) := by
  intro k hk x hx
  have deg : (k : WithTop ℕ∞) ≤ ord := WithTop.coe_le_coe.mpr le_top
  have eqn := iteratedFDeriv_add_apply (((sf.sub sg).contDiffAt (so.mem_nhds hx)).of_le deg)
    ((sg.contDiffAt (so.mem_nhds hx)).of_le deg)
  change iteratedFDeriv ℝ k ((f-g)+g) x = iteratedFDeriv ℝ k (f-g) x + iteratedFDeriv ℝ k g x at eqn
  rw [sub_add_cancel] at eqn
  rw [eqn]
  exact (norm_add_le ..).trans (add_le_add (diff k hk x hx) (base k hk x hx))

end
end Conformal49.BackgroundDifferences
