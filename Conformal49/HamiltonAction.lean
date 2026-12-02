import Conformal49.HamiltonFamily

/-! First variation of the quartic Hamilton action with arbitrary initial frequencies. -/
namespace Conformal49.HamiltonFamily.Patch
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open Schlafli.DirectionalJetWords (dir dir_smooth dir_congr swap)
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff
noncomputable section
variable {Ω : Set E} {G : E → W} {p₀ : PhaseSpace}

/-- The pullback of momentum times position variation, with independent
variations of time, starting position and initial momentum. The coefficient
three is the action correction for a Hamiltonian homogeneous of degree four. -/
theorem action_column (a : Patch Ω G p₀) (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {z : TimePhase} (hz : z ∈ a.strip)
    (s : ℝ) (v : PhaseSpace) :
    a.mom z ⬝ᵥ dir (s,v) a.pos z =
      z.2.2 ⬝ᵥ v.1 + 3 * z.1 * fderiv ℝ (energy G) z.2 v + 4 * s * energy G z.2 := by
  let e : TimePhase := (1,0)
  let H := energy G
  let U (u : TimePhase) := H u.2
  have sh : ContDiffOn ℝ ord H (Ω ×ˢ univ) := moving_determinant_smooth op hg piv
  have dh {p : PhaseSpace} (h : p.1 ∈ Ω) :=
    ((sh.contDiffAt ((op.prod isOpen_univ).mem_nhds (show p ∈ Ω ×ˢ univ from ⟨h,trivial⟩))).differentiableAt (by simp [ord])).hasFDerivAt
  have dr {u : TimePhase} (h : u ∈ a.strip) :=
    ((a.smooth.contDiffAt (a.open_strip.mem_nhds h)).differentiableAt (by simp [ord])).hasFDerivAt
  have dR (u : TimePhase) (h : u ∈ a.strip) (b : TimePhase) : dir b a.pos u = (dir b a.ray u).1 :=
    congrArg (fun d : TimePhase →L[ℝ] E => d b) (dr h).fst.fderiv
  have dK (u : TimePhase) (h : u ∈ a.strip) (b : TimePhase) : dir b a.mom u = (dir b a.ray u).2 :=
    congrArg (fun d : TimePhase →L[ℝ] E => d b) (dr h).snd.fderiv
  have dU (u : TimePhase) (h : u ∈ a.strip) : HasFDerivAt U
      ((fderiv ℝ H u.2).comp (ContinuousLinearMap.snd ℝ ℝ PhaseSpace)) u :=
    (dh (a.initial_inside h.2)).comp u hasFDerivAt_snd
  have power : EqOn (fun u => a.mom u ⬝ᵥ dir e a.pos u) (fun u => 4 * U u) a.strip := by
    intro u h
    change a.mom u ⬝ᵥ dir e a.pos u = 4 * U u
    rw [dR u h]
    change a.mom u ⬝ᵥ (fderiv ℝ a.ray u (1,0)).1 = _
    rw [a.time_column h,PhaseCoordinates.position_speed op hg piv (a.evolves u h).1,dotProduct_comm]
    exact (FourHamiltonSpeed.euler _ _).trans (congrArg (4 * ·) (a.evolves u h).2.1)
  have energy_eq : EqOn (H ∘ a.ray) U a.strip := fun u h => (a.evolves u h).2.1
  have deriv_pair (u : TimePhase) (h : u ∈ a.strip) (b : TimePhase) :
      dir e (fun w => a.mom w ⬝ᵥ dir b a.pos w) u = 3 * fderiv ℝ H u.2 b.2 := by
    have hm : DifferentiableAt ℝ a.mom u := (dr h).snd.differentiableAt
    have dm (b' : TimePhase) :=
      ((dir_smooth a.open_strip a.smooth_pos b').contDiffAt (a.open_strip.mem_nhds h)).differentiableAt (by simp [ord])
    have d := dir_congr a.open_strip power b h
    have dg := (dU u h).const_mul (4 : ℝ)
    change _ = fderiv ℝ (fun w => 4 * U w) u b at d
    rw [dg.fderiv] at d
    change dir b (fun w => a.mom w ⬝ᵥ dir e a.pos w) u = 4 * fderiv ℝ H u.2 b.2 at d
    rw [RayVariation.dir_dot hm (dm e)] at d
    have eqn := dir_congr a.open_strip energy_eq b h
    have de := (dh (a.evolves u h).1).comp u (dr h)
    change fderiv ℝ (H ∘ a.ray) u b = fderiv ℝ U u b at eqn
    rw [de.fderiv,(dU u h).fderiv] at eqn
    change fderiv ℝ H (a.ray u) (dir b a.ray u) = fderiv ℝ H u.2 b.2 at eqn
    have spec := RayVariation.differential_hamiltonian H (a.ray u) (dir b a.ray u).1 (dir b a.ray u).2
    rw [Prod.eta,eqn] at spec
    rw [RayVariation.dir_dot hm (dm b),swap (a.smooth_pos.contDiffAt (a.open_strip.mem_nhds h)) e b]
    have timeK : dir e a.mom u = (field H (a.ray u)).2 :=
      (dK u h e).trans (congrArg Prod.snd (a.time_column h))
    have timeR : dir e a.pos u = (field H (a.ray u)).1 :=
      (dR u h e).trans (congrArg Prod.fst (a.time_column h))
    rw [dK u h b,timeR,dotProduct_comm (dir b a.ray u).2] at d
    rw [timeK,dR u h b]
    linarith only [d,spec]
  let F (u : TimePhase) := a.mom u ⬝ᵥ dir (0,v) a.pos u
  have sf : ContDiffOn ℝ ord F a.strip :=
    RayVariation.dot_smooth a.smooth_mom (dir_smooth a.open_strip a.smooth_pos _)
  let c := 3 * fderiv ℝ H z.2 v
  have line (t : ℝ) (h : t ∈ Ioo (-a.T) a.T) : HasDerivAt (fun q : ℝ => F (q,z.2) - q*c) 0 t := by
    have h' : (t,z.2) ∈ a.strip := ⟨h,hz.2⟩
    have pos : HasDerivAt (fun q : ℝ => F (q,z.2)) c t :=
      (time_direction ((sf.contDiffAt (a.open_strip.mem_nhds h')).differentiableAt (by simp [ord]))).congr_deriv
        (deriv_pair _ h' (0,v))
    simpa using pos.sub ((hasDerivAt_id' t).mul_const c)
  have const := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t h => (line t h).differentiableAt.differentiableWithinAt) (fun t h => (line t h).deriv) hz.1 a.zero_time
  have start : F (0,z.2) = z.2.2 ⬝ᵥ v.1 := by
    have h' : ((0:ℝ),z.2) ∈ a.strip := ⟨a.zero_time,hz.2⟩
    change (a.ray (0,z.2)).2 ⬝ᵥ dir (0,v) a.pos (0,z.2) = _
    rw [a.initial _ hz.2,dR _ h']
    simp only [dir,a.initial_columns hz.2,zero_smul,zero_add]
  change F z - z.1*c = F (0,z.2) - 0*c at const
  rw [start,zero_mul,sub_zero] at const
  have split : (s,v) = s • e + (0,v) := by ext <;> simp [e]
  change a.mom z ⬝ᵥ fderiv ℝ a.pos z (s,v) = _
  rw [split,map_add,map_smul,dotProduct_add,dotProduct_smul]
  change s * (a.mom z ⬝ᵥ dir e a.pos z) + F z = _
  have euler : a.mom z ⬝ᵥ dir e a.pos z = 4 * H z.2 := power hz
  rw [euler]
  dsimp only [c] at const
  change s * (4 * H z.2) + F z = z.2.2 ⬝ᵥ v.1 + 3*z.1*fderiv ℝ H z.2 v + 4*s*H z.2
  linear_combination const

end
end Conformal49.HamiltonFamily.Patch
