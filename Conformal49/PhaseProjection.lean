import Conformal49.HamiltonAction

/-! Inverting the projection to elapsed time, final position and initial covector. -/
namespace Conformal49.HamiltonFamily.Patch
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff
noncomputable section
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace}

def projection (a : Patch Ω G p₀) (z : TimePhase) : TimePhase := (z.1,(a.pos z,z.2.2))

structure Inverse (a : Patch Ω G p₀) where
  U : Set TimePhase
  lift : TimePhase → TimePhase
  openU : IsOpen U
  center : (0,p₀) ∈ U
  base_lift : lift (0,p₀) = (0,p₀)
  smooth : ContDiffOn ℝ ord lift U
  inside : ∀ z ∈ U, lift z ∈ a.strip
  reaches : ∀ z ∈ U, a.projection (lift z) = z

theorem smooth_projection (a : Patch Ω G p₀) : ContDiffOn ℝ ord a.projection a.strip :=
  contDiffOn_fst.prodMk (a.smooth_pos.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)

theorem projection_derivative (a : Patch Ω G p₀) {z : TimePhase} (hz : z ∈ a.strip) (v : TimePhase) :
    fderiv ℝ a.projection z v = (v.1,(fderiv ℝ a.pos z v,v.2.2)) := by
  have dr := ((a.smooth_pos.contDiffAt (a.open_strip.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  let f := ContinuousLinearMap.fst ℝ ℝ PhaseSpace
  let k := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ PhaseSpace)
  have dp : HasFDerivAt a.projection (f.prod ((fderiv ℝ a.pos z).prod k)) z :=
    f.hasFDerivAt.prodMk (dr.prodMk k.hasFDerivAt)
  rw [dp.fderiv]; rfl

theorem exists_inverse (a : Patch Ω G p₀) : Nonempty a.Inverse := by
  let w : PhaseSpace := ((field (energy G) p₀).1,0)
  let e := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ PhaseSpace)
    (ContinuousLinearMap.toSpanSingleton ℝ w)
  have at0 : ((0:ℝ),p₀) ∈ a.strip := ⟨a.zero_time,a.center⟩
  have d := ((a.smooth_projection.contDiffAt (a.open_strip.mem_nhds at0)).differentiableAt (by simp [ord])).hasFDerivAt
  have dr := ((a.smooth.contDiffAt (a.open_strip.mem_nhds at0)).differentiableAt (by simp [ord])).hasFDerivAt
  have dg : HasFDerivAt a.projection e.toContinuousLinearMap (0,p₀) := by
    apply d.congr_fderiv
    apply ContinuousLinearMap.ext
    rintro ⟨s,v⟩
    rw [a.projection_derivative at0]
    have data : fderiv ℝ a.pos (0,p₀) (s,v) = (s • field (energy G) p₀ + v).1 :=
      (congrArg (fun D : TimePhase →L[ℝ] E => D (s,v)) dr.fst.fderiv).trans
        (congrArg Prod.fst (a.initial_columns a.center s v))
    rw [data]
    change (s,(s • (field (energy G) p₀).1 + v.1,v.2)) = (s,v+s • w)
    ext <;> simp [w,add_comm]
  obtain ⟨U,b,uo,yu,b₀,sb,inv⟩ := LocalFlow.inverse_on_open a.open_strip a.smooth_projection at0 e dg
  have ctr : a.projection (0,p₀) = (0,p₀) := by simp [projection,pos,a.initial _ a.center]
  rw [ctr] at yu b₀
  exact ⟨⟨U,b,uo,yu,b₀,sb,fun z h => (inv z h).1,fun z h => (inv z h).2.1⟩⟩

namespace Inverse
variable {a : Patch Ω G p₀} (c : a.Inverse)

theorem lift_derivative {z : TimePhase} (hz : z ∈ c.U) (v : TimePhase) :
    let b := fderiv ℝ c.lift z v
    (b.1,(fderiv ℝ a.pos (c.lift z) b,b.2.2)) = v := by
  have dc := ((c.smooth.contDiffAt (c.openU.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  have dp := ((a.smooth_projection.contDiffAt (a.open_strip.mem_nhds (c.inside z hz))).differentiableAt (by simp [ord])).hasFDerivAt
  have eqn : (fun q : TimePhase => q) =ᶠ[𝓝 z] a.projection ∘ c.lift := by
    filter_upwards [c.openU.mem_nhds hz] with q hq
    exact (c.reaches q hq).symm
  have e := ((dp.comp z dc).congr_of_eventuallyEq eqn).unique (hasFDerivAt_id z)
  have applied : fderiv ℝ a.projection (c.lift z) (fderiv ℝ c.lift z v) = v :=
    congrArg (fun D : TimePhase →L[ℝ] TimePhase => D v) e
  rwa [a.projection_derivative (c.inside z hz)] at applied

theorem initial {p : PhaseSpace} (hp : ((0:ℝ),p) ∈ c.U) : c.lift (0,p) = (0,p) := by
  let u := c.lift (0,p)
  have data : a.projection u = (0,p) := c.reaches _ hp
  have time : u.1 = 0 := congrArg Prod.fst data
  have k : u.2.2 = p.2 := congrArg (fun z : TimePhase => z.2.2) data
  have posEq : a.pos u = p.1 := congrArg (fun z : TimePhase => z.2.1) data
  have eqt : u = (0,u.2) := Prod.ext time rfl
  have xr : a.pos u = u.2.1 := by
    calc a.pos u = a.pos (0,u.2) := congrArg a.pos eqt
         _ = u.2.1 := congrArg Prod.fst (a.initial _ (c.inside _ hp).2)
  exact Prod.ext time (Prod.ext (xr.symm.trans posEq) k)
end Inverse
end
end Conformal49.HamiltonFamily.Patch
