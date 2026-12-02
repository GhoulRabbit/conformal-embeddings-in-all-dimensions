import Conformal49.PhaseInitialData
import Conformal49.ReferenceRays
import Conformal49.LocalFlow

/-! A smooth family of determinant bicharacteristics on one two-sided time interval. -/
namespace Conformal49.PhaseRays
open Set Filter Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open CharacteristicReduction
open ReferenceRays (PhaseSpace field)
open scoped Topology ContDiff

noncomputable section

def energy (G : E → W) (z : PhaseSpace) : ℝ := polynomial (principalCoefficient G z.1,z.2)

/-- For the moving geometric system, a single flow carries the characteristic Cauchy
data of a whole open section. Time and the initial point are joint smooth variables;
the determinant stays exactly zero. -/
theorem family {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {x₀ : E} (hx : x₀ ∈ Ω) (ξ : X) (char : energy G (x₀,ξ) = 0)
    (simple : gradient (principalCoefficient G x₀,ξ) ≠ 0) :
    ∃ (j : Fin 4) (U : Set E) (P : E → X) (δ T : ℝ) (ray : ℝ × E → PhaseSpace),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ord P U ∧ P x₀ = ξ ∧ 0 < δ ∧ 0 < T ∧
      ContDiffOn ℝ ord ray (Ioo (-T) T ×ˢ U) ∧ ∀ y ∈ U,
      (∀ v : E, v j = 0 → P y ⬝ᵥ v = ξ ⬝ᵥ v) ∧ δ < |gradient (principalCoefficient G y,P y) j| ∧
      ray (0,y) = (y,P y) ∧ ∀ t ∈ Ioo (-T) T, (ray (t,y)).1 ∈ Ω ∧ energy G (ray (t,y)) = 0 ∧
        HasDerivAt (fun s : ℝ => ray (s,y)) (field (energy G) (ray (t,y))) t := by
  obtain ⟨j,B,P,δ,bo,xb,bsub,sp,initial,positive,cauchy⟩ :=
    PhaseInitialData.transverse_data op hg piv hx ξ char simple
  let D := Ω ×ˢ (univ : Set E)
  have dop : IsOpen D := op.prod isOpen_univ
  have hH : ContDiffOn ℝ ord (energy G) D := moving_determinant_smooth op hg piv
  have sv : ContDiffOn ℝ ord (field (energy G)) D := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have df := (hH.contDiffAt (dop.mem_nhds hz)).fderiv_right (m := ord) (by simp [ord])
    exact (contDiffAt_pi.mpr fun i => df.clm_apply (g := fun _ => ((0:E),unitVector i)) contDiffAt_const).prodMk
      (contDiffAt_pi.mpr fun i => (df.clm_apply (g := fun _ => (unitVector i,(0:E))) contDiffAt_const).neg)
  have base : (x₀,P x₀) ∈ D := ⟨hx,mem_univ _⟩
  obtain ⟨Q,F,qo,q₀,sF,f₀,ode⟩ := LocalFlow.flow_on_open dop sv base
  let S := (univ : Set ℝ) ×ˢ B
  have so : IsOpen S := isOpen_univ.prod bo
  let a (z : ℝ × E) := (z.1,(z.2,P z.2))
  have sa : ContDiffOn ℝ ord a S :=
    contDiffOn_fst.prodMk (contDiffOn_snd.prodMk (sp.comp contDiffOn_snd (fun _ h => h.2)))
  let N := S ∩ a ⁻¹' Q
  have no : IsOpen N := sa.continuousOn.isOpen_inter_preimage so qo
  have xn : ((0:ℝ),x₀) ∈ N := ⟨⟨mem_univ _,xb⟩,q₀⟩
  obtain ⟨V,U,vo,t₀,uo,xu,rect⟩ := mem_nhds_prod_iff'.mp (no.mem_nhds xn)
  obtain ⟨T,hT,ball⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds t₀)
  have strip : Ioo (-T) T ×ˢ U ⊆ N := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    exact rect ⟨ball (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr ht)),hy⟩
  have h0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have bU : U ⊆ B := fun y hy => (@strip (0,y) ⟨h0,hy⟩).1.2
  let ray := F ∘ a
  have sr : ContDiffOn ℝ ord ray (Ioo (-T) T ×ˢ U) :=
    sF.comp (sa.mono (fun _ h => (strip h).1)) (fun _ h => (strip h).2)
  refine ⟨j,U,P,δ,T,ray,uo,xu,bU.trans bsub,sp.mono bU,initial,positive,hT,sr,?_⟩
  intro y hy
  have zero := f₀ (y,P y) (@strip (0,y) ⟨h0,hy⟩).2
  have conditions := cauchy y (bU hy)
  refine ⟨conditions.2.2,conditions.2.1,zero,?_⟩
  have sol (t : ℝ) (ht : t ∈ Ioo (-T) T) := ode (a (t,y)) (@strip (t,y) ⟨ht,hy⟩).2
  have de (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      HasDerivAt (fun s : ℝ => energy G (ray (s,y))) 0 t := by
    have deriv := ((hH.contDiffAt (dop.mem_nhds (sol t ht).2.1)).differentiableAt (by simp [ord])).hasFDerivAt
    exact (deriv.comp_hasDerivAt t (sol t ht).2.2).congr_deriv (ReferenceRays.field_conserves _ _)
  intro t ht
  have eqn := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (de s hs).differentiableAt.differentiableWithinAt) (fun s hs => (de s hs).deriv) ht h0
  exact ⟨(sol t ht).2.1.1,eqn.trans ((congrArg (energy G) zero).trans conditions.1),(sol t ht).2.2⟩

end
end Conformal49.PhaseRays
