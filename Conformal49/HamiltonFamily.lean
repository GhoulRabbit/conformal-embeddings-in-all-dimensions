import Conformal49.RayVariation

/-! Geometric Hamilton flow from an open set of positions and frequencies. -/
namespace Conformal49.HamiltonFamily
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff
noncomputable section

abbrev TimePhase := ℝ × PhaseSpace

/-- The same spatial-and-frequency domain and time interval are used for the whole family. -/
structure Patch (Ω : Set E) (G : E → W) (p₀ : PhaseSpace) where
  B : Set PhaseSpace
  T : ℝ
  ray : TimePhase → PhaseSpace
  openB : IsOpen B
  center : p₀ ∈ B
  positive : 0 < T
  smooth : ContDiffOn ℝ ord ray (Ioo (-T) T ×ˢ B)
  initial : ∀ p ∈ B, ray (0,p) = p
  evolves : ∀ z ∈ Ioo (-T) T ×ˢ B, (ray z).1 ∈ Ω ∧ energy G (ray z) = energy G z.2 ∧
    HasDerivAt (fun s : ℝ => ray (s,z.2)) (field (energy G) (ray z)) z.1

variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace}

theorem exists_patch (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) (base : p₀.1 ∈ Ω) : Nonempty (Patch Ω G p₀) := by
  let H := energy G
  let D := Ω ×ˢ (univ : Set E)
  have dop : IsOpen D := op.prod isOpen_univ
  have hH : ContDiffOn ℝ ord H D := moving_determinant_smooth op hg piv
  have sv : ContDiffOn ℝ ord (field H) D := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have df := (hH.contDiffAt (dop.mem_nhds hz)).fderiv_right (m := ord) (by simp [ord])
    exact (contDiffAt_pi.mpr fun i => df.clm_apply (g := fun _ => ((0:E),unitVector i)) contDiffAt_const).prodMk
      (contDiffAt_pi.mpr fun i => (df.clm_apply (g := fun _ => (unitVector i,(0:E))) contDiffAt_const).neg)
  obtain ⟨Q,F,qo,q₀,sF,f₀,ode⟩ :=
    LocalFlow.flow_on_open dop sv (show p₀ ∈ D from ⟨base,mem_univ _⟩)
  obtain ⟨V,B,vo,zv,bo,pb,rect⟩ := mem_nhds_prod_iff'.mp (qo.mem_nhds q₀)
  obtain ⟨T,hT,ball⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds zv)
  have strip : Ioo (-T) T ×ˢ B ⊆ Q := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    exact rect ⟨ball (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr ht)),hy⟩
  have h0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  refine ⟨⟨B,T,F,bo,pb,hT,sF.mono strip,fun p hp => f₀ p (@strip (0,p) ⟨h0,hp⟩),?_⟩⟩
  rintro ⟨t,p⟩ ⟨ht,hp⟩
  have sol (s : ℝ) (hs : s ∈ Ioo (-T) T) := ode (s,p) (@strip (s,p) ⟨hs,hp⟩)
  have de (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt (fun v : ℝ => H (F (v,p))) 0 s := by
    have d := ((hH.contDiffAt (dop.mem_nhds (sol s hs).2.1)).differentiableAt (by simp [ord])).hasFDerivAt
    exact (d.comp_hasDerivAt s (sol s hs).2.2).congr_deriv (ReferenceRays.field_conserves _ _)
  have eqn := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (de s hs).differentiableAt.differentiableWithinAt) (fun s hs => (de s hs).deriv) ht h0
  exact ⟨(sol t ht).2.1.1,eqn.trans (congrArg H (f₀ p (@strip (0,p) ⟨h0,hp⟩))),(sol t ht).2.2⟩

namespace Patch
variable (a : Patch Ω G p₀)
def strip := Ioo (-a.T) a.T ×ˢ a.B
theorem open_strip : IsOpen a.strip := isOpen_Ioo.prod a.openB
theorem zero_time : (0:ℝ) ∈ Ioo (-a.T) a.T := ⟨neg_lt_zero.mpr a.positive,a.positive⟩
theorem initial_inside {p : PhaseSpace} (h : p ∈ a.B) : p.1 ∈ Ω := by
  have e := (a.evolves (0,p) ⟨a.zero_time,h⟩).1
  rwa [a.initial p h] at e

def pos (z : TimePhase) := (a.ray z).1
def mom (z : TimePhase) := (a.ray z).2
theorem smooth_pos : ContDiffOn ℝ ord a.pos a.strip := contDiffOn_fst.comp a.smooth (fun _ _ => mem_univ _)
theorem smooth_mom : ContDiffOn ℝ ord a.mom a.strip := contDiffOn_snd.comp a.smooth (fun _ _ => mem_univ _)

theorem time_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : TimePhase → F} {z : TimePhase} (df : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s : ℝ => f (s,z.2)) (fderiv ℝ f z (1,0)) z.1 :=
  df.hasFDerivAt.comp_hasDerivAt_of_eq z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) (Prod.eta z)

theorem time_column {z : TimePhase} (h : z ∈ a.strip) :
    fderiv ℝ a.ray z (1,0) = field (energy G) (a.ray z) :=
  (time_direction ((a.smooth.contDiffAt (a.open_strip.mem_nhds h)).differentiableAt (by simp [ord]))).unique (a.evolves z h).2.2

theorem initial_columns {p : PhaseSpace} (hp : p ∈ a.B) (s : ℝ) (v : PhaseSpace) :
    fderiv ℝ a.ray (0,p) (s,v) = s • field (energy G) p + v := by
  have hz : ((0:ℝ),p) ∈ a.strip := ⟨a.zero_time,hp⟩
  let L := ContinuousLinearMap.inr ℝ ℝ PhaseSpace
  have d := ((a.smooth.contDiffAt (a.open_strip.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  have eqn : (fun q : PhaseSpace => q) =ᶠ[𝓝 p] (fun q => a.ray (0,q)) := by
    filter_upwards [a.openB.mem_nhds hp] with q hq
    exact (a.initial q hq).symm
  have idD := ((d.comp p L.hasFDerivAt).congr_of_eventuallyEq eqn).unique (hasFDerivAt_id p)
  have space : fderiv ℝ a.ray (0,p) (0,v) = v := congrArg (fun D : PhaseSpace →L[ℝ] PhaseSpace => D v) idD
  have split : (s,v) = s • ((1,0) : TimePhase) + (0,v) := by ext <;> simp
  rw [split,map_add,map_smul,a.time_column hz,a.initial _ hp,space]
end Patch
end
end Conformal49.HamiltonFamily
