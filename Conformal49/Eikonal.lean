import Conformal49.RayVariation
import Conformal49.CharacteristicAmplitudes

/-! A characteristic phase with prescribed differential, constructed from the moving metric. -/
namespace Conformal49.Eikonal

open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open Schlafli.DirectionalJetWords (dir)
open CharacteristicReduction CharacteristicCharts CharacteristicTransport RayAmplitude
open ReferenceRays (PhaseSpace)
open PhaseRays (energy)
open scoped Topology ContDiff

noncomputable section

/-- Given a regular characteristic covector at just one point, construct a smooth
optical function on an open spatial neighborhood. Its differential is the transported
Hamiltonian momentum everywhere and takes the prescribed value at the centre. -/
theorem local_phase {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {x₀ : E} (hx : x₀ ∈ Ω) (ξ : X) (char : energy G (x₀,ξ) = 0)
    (simple : gradient (principalCoefficient G x₀,ξ) ≠ 0) :
    ∃ (U : Set E) (φ : E → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ord φ U ∧ φ x₀ = 0 ∧ differential φ x₀ = ξ ∧
      ∀ x ∈ U, (symbol G φ x).det = 0 := by
  obtain ⟨j,B,P,T,ray,bo,xb,_,ht,_,p₀,sr,chart,works⟩ :=
    PhaseCoordinates.geometric_chart op hg piv hx ξ char simple
  obtain ⟨U,t,y,uo,xu,st,sy,tc,yc,sectionData⟩ := chart
  let q (x : E) := (t x,y x)
  let R (z : ℝ × E) := (ray z).1
  let K (z : ℝ × E) := (ray z).2
  let S := Ioo (-T) T ×ˢ B
  have so : IsOpen S := isOpen_Ioo.prod bo
  have sR : ContDiffOn ℝ ord R S := contDiffOn_fst.comp sr (fun _ _ => mem_univ _)
  have reach {x : E} (h : x ∈ U) : R (q x) = x := (sectionData x h).2.2
  have dom {x : E} (h : x ∈ U) : q x ∈ S := (sectionData x h).1
  have inside : U ⊆ Ω := by
    intro x h
    have eqn := (works (y x) (dom h).2).2.2 (t x) (dom h).1
    exact reach h ▸ eqn.1
  have pair := RayVariation.pairing op bo hg piv ht sr (fun z h => (works z h).2.1)
    (fun z h => (works z h).2.2)
  let L : E →L[ℝ] ℝ := ∑ k, ξ k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k
  have acts (v : E) : L v = ξ ⬝ᵥ v := by
    simp [L,ContinuousLinearMap.sum_apply,dotProduct]
  let φ (x : E) := L (y x-x₀)
  have smoothφ : ContDiffOn ℝ ord φ U := L.contDiff.comp_contDiffOn (sy.sub contDiffOn_const)
  have phi0 : φ x₀ = 0 := by simp [φ,yc]
  have grad (x : E) (h : x ∈ U) : differential φ x = K (q x) := by
    have dt := ((st.contDiffAt (uo.mem_nhds h)).differentiableAt (by simp [ord])).hasFDerivAt
    have dy := ((sy.contDiffAt (uo.mem_nhds h)).differentiableAt (by simp [ord])).hasFDerivAt
    have dq := dt.prodMk dy
    have dφ : HasFDerivAt φ (L.comp (fderiv ℝ y x)) x :=
      L.hasFDerivAt.comp x (dy.sub_const x₀)
    have dr := ((sR.contDiffAt (so.mem_nhds (dom h))).differentiableAt (by simp [ord])).hasFDerivAt
    have cover : (fun z : E => z) =ᶠ[𝓝 x] R ∘ q := by
      filter_upwards [uo.mem_nhds h] with z hz
      exact (reach hz).symm
    have inv := ((dr.comp x dq).congr_of_eventuallyEq cover).unique (hasFDerivAt_id x)
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j
    have fixed : (fun _ : E => x₀ j) =ᶠ[𝓝 x] (π ∘ y) := by
      filter_upwards [uo.mem_nhds h] with z hz
      exact (sectionData z hz).2.1.symm
    have tangent := (((π.hasFDerivAt.comp x dy).congr_of_eventuallyEq fixed).unique (hasFDerivAt_const (x₀ j) x))
    have identity (v : E) : fderiv ℝ φ x v = K (q x) ⬝ᵥ v := by
      let τ := fderiv ℝ t x v
      let b := fderiv ℝ y x v
      have transported := pair (q x) (dom h) τ b
      have pos : dir (τ,b) R (q x) = v := congrArg (fun d : E →L[ℝ] E => d v) inv
      change K (q x) ⬝ᵥ dir (τ,b) R (q x) = P (y x) ⬝ᵥ b at transported
      rw [pos] at transported
      have bj : b j = 0 := congrArg (fun d : E →L[ℝ] ℝ => d v) tangent
      rw [dφ.fderiv]
      change L b = _
      rw [acts,← (works (y x) (dom h).2).1 b bj,← transported]
    funext i
    change fderiv ℝ φ x (axis i) = _
    rw [identity]
    simp [dotProduct,axis,Pi.single_apply]
  have q0 : q x₀ = (0,x₀) := Prod.ext tc yc
  have k0 : K (q x₀) = ξ := by
    rw [q0]; exact (congrArg Prod.snd (works x₀ xb).2.1).trans p₀
  refine ⟨U,φ,uo,xu,inside,smoothφ,phi0,(grad _ xu).trans k0,?_⟩
  intro x h
  have eqn := ((works (y x) (dom h).2).2.2 (t x) (dom h).1).2.1
  change polynomial (principalCoefficient G (R (q x)),K (q x)) = 0 at eqn
  change polynomial (principalCoefficient G x,differential φ x) = 0
  rw [reach h] at eqn
  rwa [grad _ h]

/-- Build all ingredients of an oscillatory approximate solution directly from
geometric data, a single regular characteristic covector, and the forcing. -/
theorem geometric_wave {Ω : Set E} (op : IsOpen Ω) {G : E → W} {f : E → X}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {x₀ : E} (hx : x₀ ∈ Ω) (ξ : X) (char : energy G (x₀,ξ) = 0)
    (simple : gradient (principalCoefficient G x₀,ξ) ≠ 0)
    (hf : ContDiffOn ℝ ord f Ω) (initial : ℝ) :
    ∃ (U : Set E) (φ α : E → ℝ) (i j : I), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧
      ContDiffOn ℝ ord φ U ∧ φ x₀ = 0 ∧ differential φ x₀ = ξ ∧
      (∀ x ∈ U, (symbol G φ x).det = 0) ∧ ContDiffOn ℝ ord α U ∧ α x₀ = initial ∧
      (∀ x ∈ U, scalarTransport G φ α i j x = left (symbol G φ x) i ⬝ᵥ f x) ∧
      (∀ k, ContDiffOn ℝ ord (correction G φ α i j f k) U) ∧
      ∀ {K : Set E}, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ freq : ℝ, 0 < freq → ∀ x ∈ K,
        ‖reducedOperator G (wave freq φ (times α (polar G φ i j)) (correction G φ α i j f)) x -
          sine freq φ x • f x‖ ≤ C / freq := by
  obtain ⟨V,φ,vo,xv,sub,sφ,φ0,dφ,eq⟩ := local_phase op hg piv hx ξ char simple
  have reg : drift G φ x₀ ≠ 0 := by simpa [drift,dφ] using simple
  obtain ⟨i,j,U,α,uo,xu,uv,sα,α0,sol,sc,err⟩ := CharacteristicAmplitudes.solve_on_phase vo
    (hg.mono sub) (fun x h => piv x (sub h)) sφ eq (hf.mono sub) xv reg initial
  exact ⟨U,φ,α,i,j,uo,xu,uv.trans sub,sφ.mono uv,φ0,dφ,fun x h => eq x (uv h),sα,α0,
    fun x h => (sol x h).2,sc,err⟩

end
end Conformal49.Eikonal
