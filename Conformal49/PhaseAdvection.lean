import Conformal49.PhaseCover
import Conformal49.OscillatoryWords

/-! The initial position is constant along the transport field of any generating phase. -/
namespace Conformal49.PhaseAdvection
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi OscillatoryWords
open DirectionalJetWords (dir dir_congr swap)
open scoped Topology ContDiff
noncomputable section

def drift (G : E → W) (S : TimePhase → ℝ) (z : TimePhase) : TimePhase :=
  (1,(gradient (principalCoefficient G z.2.1,covector S z),0))

theorem momentum_eq {Ω : Set E} {G : E → W} {U : Set TimePhase} {S Y K}
    (law : Generates Ω G U S Y K) {z : TimePhase} (hz : z ∈ U) : covector S z = K z := by
  funext j
  have h := (law.2.2.2.2 z hz).2.2 (spatial (unitVector j))
  change covector S z j = K z ⬝ᵥ unitVector j + Y z ⬝ᵥ 0 - 0 * _ at h
  simpa [dotProduct,unitVector] using h

theorem foot_constant {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U) {S Y K}
    (law : Generates Ω G U S Y K) {z : TimePhase} (hz : z ∈ U) :
    fderiv ℝ Y z (drift G S z) = 0 := by
  let H := PhaseRays.energy G
  let point (q : TimePhase) := (q.2.1,K q)
  let g := gradient (principalCoefficient G z.2.1,K z)
  let v : TimePhase := (1,(g,0))
  have vv : drift G S z = v := by simp only [drift,momentum_eq law hz,v,g]
  let dx := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ ReferenceRays.PhaseSpace)
  have dk := ((law.2.2.1.contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  have dy := ((law.2.1.contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])).hasFDerivAt
  have dp : HasFDerivAt point (dx.prod (fderiv ℝ K z)) z := dx.hasFDerivAt.prodMk dk
  have sp : ContDiffOn ℝ ord H (Ω ×ˢ univ) := moving_determinant_smooth op hg piv
  have hh := ((sp.contDiffAt ((op.prod isOpen_univ).mem_nhds
    (show point z ∈ Ω ×ˢ univ from ⟨(law.2.2.2.2 z hz).1,trivial⟩))).differentiableAt (by simp [ord])).hasFDerivAt
  have rhs : EqOn (dir v S) (fun q => K q ⬝ᵥ g - H (point q)) U := by
    intro q hq
    have h := (law.2.2.2.2 q hq).2.2 v
    change dir v S q = K q ⬝ᵥ g + Y q ⬝ᵥ 0 - 1 * H (point q) at h
    simpa using h
  rw [vv]
  funext j
  let b : TimePhase := (0,(0,unitVector j))
  have coord : EqOn (dir b S) (fun q => Y q j) U := by
    intro q hq
    have h := (law.2.2.2.2 q hq).2.2 b
    change dir b S q = K q ⬝ᵥ 0 + Y q ⬝ᵥ unitVector j - 0 * _ at h
    simpa [dotProduct,unitVector] using h
  let D := fderiv ℝ K z b
  have dH : dir b (fun q => H (point q)) z = g ⬝ᵥ D := by
    change fderiv ℝ (H ∘ point) z b = _
    rw [(hh.comp z dp).fderiv]
    change fderiv ℝ H (point z) (0,D) = _
    rw [RayVariation.differential_hamiltonian,PhaseCoordinates.position_speed op hg piv (law.2.2.2.2 z hz).1]
    simp [g,point]
  have dotd := RayVariation.dir_dot (b := fun _ : TimePhase => g) dk.differentiableAt (differentiableAt_const g) b
  have ddot : DifferentiableAt ℝ (fun q : TimePhase => K q ⬝ᵥ g) z :=
    ((RayVariation.dot_smooth law.2.2.1 contDiffOn_const).contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])
  have cancel : dir b (fun q => K q ⬝ᵥ g - H (point q)) z = 0 := by
    change fderiv ℝ (fun q => (K q ⬝ᵥ g) - H (point q)) z b = 0
    have subH : DifferentiableAt ℝ (fun q => H (point q)) z := (hh.comp z dp).differentiableAt
    rw [fderiv_sub ddot subH,ContinuousLinearMap.sub_apply]
    change dir b (fun q => K q ⬝ᵥ g) z - dir b (fun q => H (point q)) z = 0
    rw [dotd,dH]
    simp [dir,D,dotProduct_comm (fderiv ℝ K z b) g]
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j
  have comp : dir v (fun q => Y q j) z = fderiv ℝ Y z v j :=
    congrArg (fun L : TimePhase →L[ℝ] ℝ => L v) (π.hasFDerivAt.comp z dy).fderiv
  change fderiv ℝ Y z v j = 0
  rw [← comp,← dir_congr uo coord v hz,swap (law.1.contDiffAt (uo.mem_nhds hz)) v b,
    dir_congr uo rhs b hz,cancel]

/-- Every smooth cutoff of the initial position solves the homogeneous transport
equation, whatever its support. Its support can be chosen after the flow chart. -/
theorem cutoff_constant {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U) {S Y K}
    (law : Generates Ω G U S Y K) {z : TimePhase} (hz : z ∈ U) (χ : E → ℝ)
    (reg : DifferentiableAt ℝ χ (Y z)) :
    fderiv ℝ (χ ∘ Y) z (drift G S z) = 0 := by
  have dy := (law.2.1.contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord])
  rw [(reg.hasFDerivAt.comp z dy.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    foot_constant op hg piv uo law hz,map_zero]

end
end Conformal49.PhaseAdvection
