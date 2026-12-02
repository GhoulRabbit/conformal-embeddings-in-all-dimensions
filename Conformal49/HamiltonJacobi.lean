import Conformal49.PhaseProjection

/-! A real generating function for the full, short-time Hamilton evolution. -/
namespace Conformal49.HamiltonJacobi
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open HamiltonFamily
open scoped Topology ContDiff
noncomputable section

private def action (G : E → W) (z : TimePhase) : ℝ :=
  z.2.2 ⬝ᵥ z.2.1 + 3 * z.1 * energy G z.2

private theorem smooth_action {Ω : Set E} {G : E → W} {p₀ : PhaseSpace}
    (a : Patch Ω G p₀) (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) : ContDiffOn ℝ ord (action G) a.strip := by
  have sh : ContDiffOn ℝ ord (energy G) (Ω ×ˢ univ) := moving_determinant_smooth op hg piv
  exact (RayVariation.dot_smooth (contDiff_snd.comp contDiff_snd).contDiffOn
    (contDiff_fst.comp contDiff_snd).contDiffOn).add ((contDiffOn_const.mul contDiffOn_fst).mul
      (sh.comp contDiffOn_snd (fun _ h => ⟨a.initial_inside h.2,trivial⟩)))

private theorem action_differential {Ω : Set E} {G : E → W} {p₀ : PhaseSpace}
    (a : Patch Ω G p₀) (op : IsOpen Ω) (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {z : TimePhase} (hz : z ∈ a.strip) (v : TimePhase) :
    fderiv ℝ (action G) z v =
      a.mom z ⬝ᵥ fderiv ℝ a.pos z v + z.2.1 ⬝ᵥ v.2.2 - v.1 * energy G z.2 := by
  let H := energy G
  let x := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ PhaseSpace)
  let k := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ PhaseSpace)
  let t := ContinuousLinearMap.fst ℝ ℝ PhaseSpace
  let J := fun u : TimePhase => k u ⬝ᵥ x u
  let B := fun u : TimePhase => 3 * u.1 * H u.2
  have dJ := RayVariation.dir_dot (z := z) k.differentiableAt x.differentiableAt v
  change fderiv ℝ J z v = _ at dJ
  simp only [DirectionalJetWords.dir,ContinuousLinearMap.fderiv] at dJ
  have rJ : DifferentiableAt ℝ J z :=
    ((contDiffOn_univ.mp (RayVariation.dot_smooth k.contDiff.contDiffOn x.contDiff.contDiffOn)).differentiable (by simp [ord])) z
  have sh : ContDiffOn ℝ ord H (Ω ×ˢ univ) := moving_determinant_smooth op hg piv
  have sU := (sh.contDiffAt ((op.prod isOpen_univ).mem_nhds
    (show z.2 ∈ Ω ×ˢ univ from ⟨a.initial_inside hz.2,trivial⟩))).differentiableAt (by simp [ord])
  let dH := (fderiv ℝ H z.2).comp (ContinuousLinearMap.snd ℝ ℝ PhaseSpace)
  have dU : HasFDerivAt (fun u : TimePhase => H u.2) dH z := sU.hasFDerivAt.comp z hasFDerivAt_snd
  have dB : HasFDerivAt B ((3*z.1) • dH + H z.2 • ((3:ℝ) • t)) z :=
    (t.hasFDerivAt.const_mul (3:ℝ)).mul dU
  change fderiv ℝ (fun u => J u+B u) z v = _
  rw [fderiv_add rJ dB.differentiableAt,ContinuousLinearMap.add_apply,dJ,dB.fderiv]
  have e := a.action_column op hg piv hz v.1 v.2
  rw [Prod.eta] at e
  change a.mom z ⬝ᵥ fderiv ℝ a.pos z v = _ at e
  rw [e]
  change (v.2.2 ⬝ᵥ z.2.1 + z.2.2 ⬝ᵥ v.2.1) +
    ((3*z.1)*fderiv ℝ H z.2 v.2+H z.2*(3*v.1)) =
    (z.2.2 ⬝ᵥ v.2.1+3*z.1*fderiv ℝ H z.2 v.2+4*v.1*H z.2) + z.2.1 ⬝ᵥ v.2.2 - v.1*H z.2
  rw [dotProduct_comm v.2.2]; ring

def foot {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} {a : Patch Ω G p₀}
    (c : a.Inverse) (z : TimePhase) := (c.lift z).2.1

def momentum {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} {a : Patch Ω G p₀}
    (c : a.Inverse) := a.mom ∘ c.lift

def phase {Ω : Set E} {G : E → W} {p₀ : PhaseSpace} {a : Patch Ω G p₀}
    (c : a.Inverse) := action G ∘ c.lift

def Generates (Ω : Set E) (G : E → W) (U : Set TimePhase) (S : TimePhase → ℝ)
    (initialPosition momentum : TimePhase → E) : Prop :=
  ContDiffOn ℝ ord S U ∧ ContDiffOn ℝ ord initialPosition U ∧ ContDiffOn ℝ ord momentum U ∧
  (∀ p, (0,p) ∈ U → S (0,p) = p.2 ⬝ᵥ p.1 ∧ initialPosition (0,p) = p.1 ∧ momentum (0,p) = p.2) ∧
  ∀ z ∈ U, z.2.1 ∈ Ω ∧ energy G (initialPosition z,z.2.2) = energy G (z.2.1,momentum z) ∧
    ∀ v : TimePhase, fderiv ℝ S z v = momentum z ⬝ᵥ v.2.1 + initialPosition z ⬝ᵥ v.2.2 -
      v.1 * energy G (z.2.1,momentum z)

theorem generates {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {p₀ : PhaseSpace} {a : Patch Ω G p₀} (c : a.Inverse) :
    Generates Ω G c.U (phase c) (foot c) (momentum c) := by
  let S := action G ∘ c.lift
  let Y (z : TimePhase) := (c.lift z).2.1
  let K := a.mom ∘ c.lift
  have sa := smooth_action a op hg piv
  have sS : ContDiffOn ℝ ord S c.U := sa.comp c.smooth c.inside
  have sY : ContDiffOn ℝ ord Y c.U := (contDiff_fst.comp contDiff_snd).comp_contDiffOn c.smooth
  have sK : ContDiffOn ℝ ord K c.U := a.smooth_mom.comp c.smooth c.inside
  change Generates Ω G c.U S Y K
  refine ⟨sS,sY,sK,?_,?_⟩
  · intro p hp
    have eqn := c.initial hp
    have mem : (0,p) ∈ a.strip := eqn ▸ c.inside _ hp
    simp [S,Y,K,Function.comp_def,action,Patch.mom,eqn,a.initial p mem.2]
  · intro z hz
    let u := c.lift z
    have us : u ∈ a.strip := c.inside z hz
    have reaches : a.projection u = z := c.reaches z hz
    have x : a.pos u = z.2.1 := congrArg (fun v : TimePhase => v.2.1) reaches
    have k : (a.projection u).2.2 = z.2.2 := congrArg (fun v : TimePhase => v.2.2) reaches
    have flow := a.evolves u us
    have target : (z.2.1,K z) = a.ray u := Prod.ext x.symm rfl
    have before : (Y z,z.2.2) = u.2 := Prod.ext rfl k.symm
    refine ⟨x ▸ flow.1,by rw [target,before]; exact flow.2.1.symm,?_⟩
    intro v
    let d := fderiv ℝ c.lift z v
    have df := ((sa.contDiffAt (a.open_strip.mem_nhds us)).differentiableAt (by simp [ord])).hasFDerivAt
    have dl := ((c.smooth.contDiffAt (c.openU.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
    have dc : fderiv ℝ S z v = fderiv ℝ (action G) u d :=
      congrArg (fun L : TimePhase →L[ℝ] ℝ => L v) (df.comp z dl).fderiv
    have dv : (d.1,(fderiv ℝ a.pos u d,d.2.2)) = v := c.lift_derivative hz v
    have tval := congrArg (fun w : TimePhase => w.1) dv
    have xval := congrArg (fun w : TimePhase => w.2.1) dv
    have kval := congrArg (fun w : TimePhase => w.2.2) dv
    change d.1 = v.1 at tval
    change fderiv ℝ a.pos u d = v.2.1 at xval
    change d.2.2 = v.2.2 at kval
    rw [dc,action_differential a op hg piv us d,xval,kval,tval,target,flow.2.1]
    rfl

/-- The real phase starts from every nearby plane wave at once. Its space
derivative is final momentum, its frequency derivative is the starting position
and its time derivative is minus the geometric Hamiltonian at the endpoint. -/
theorem complete_integral {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    (p₀ : PhaseSpace) (base : p₀.1 ∈ Ω) :
    ∃ (U : Set TimePhase) (S : TimePhase → ℝ) (initialPosition momentum : TimePhase → E),
      IsOpen U ∧ (0,p₀) ∈ U ∧ Generates Ω G U S initialPosition momentum := by
  obtain ⟨a⟩ := exists_patch op hg piv base
  obtain ⟨c⟩ := a.exists_inverse
  exact ⟨c.U,phase c,foot c,momentum c,c.openU,c.center,generates op hg piv c⟩

end
end Conformal49.HamiltonJacobi
