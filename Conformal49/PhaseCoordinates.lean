import Conformal49.PhaseRays

/-! Inversion of the position projection of the initial characteristic section. -/
namespace Conformal49.PhaseCoordinates
open Set Filter Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff

noncomputable section

theorem position_speed {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {x : E} (hx : x ∈ Ω) (ξ : X) :
    (field (energy G) (x,ξ)).1 = gradient (principalCoefficient G x,ξ) := by
  let a := principalCoefficient G x
  let f (p : X) := polynomial (a,p)
  have sm : ContDiffOn ℝ ord (energy G) (Ω ×ˢ univ) := moving_determinant_smooth op hg piv
  have d := ((sm.contDiffAt ((op.prod isOpen_univ).mem_nhds (show (x,ξ) ∈ Ω ×ˢ univ from ⟨hx,trivial⟩))).differentiableAt (by simp [ord])).hasFDerivAt
  let k₁ := (0 : X →L[ℝ] E).prod (ContinuousLinearMap.id ℝ X)
  let k₂ := (0 : X →L[ℝ] Coeff).prod (ContinuousLinearMap.id ℝ X)
  have m₁ : HasFDerivAt (fun η : X => (x,η)) k₁ ξ := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have m₂ : HasFDerivAt (fun η : X => (a,η)) k₂ ξ := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h₁ : HasFDerivAt f ((fderiv ℝ (energy G) (x,ξ)).comp k₁) ξ := d.comp ξ m₁
  have h₂ : HasFDerivAt f ((fderiv ℝ polynomial (a,ξ)).comp k₂) ξ :=
    (polynomial_smooth.differentiable le_rfl (a,ξ)).hasFDerivAt.comp ξ m₂
  funext j
  exact congrArg (fun D : X →L[ℝ] ℝ => D (unitVector j)) (h₁.unique h₂)

/-- The variables t and y are time and the point on the initial affine hyperplane.
The inverse assigns both of them smoothly to every point of an open physical set. -/
def SectionChart (R : ℝ × E → E) (x₀ : E) (j : Fin 4) (S : Set (ℝ × E)) : Prop :=
  ∃ (U : Set E) (t : E → ℝ) (y : E → E), IsOpen U ∧ x₀ ∈ U ∧
    ContDiffOn ℝ ord t U ∧ ContDiffOn ℝ ord y U ∧ t x₀ = 0 ∧ y x₀ = x₀ ∧
    ∀ x ∈ U, (t x,y x) ∈ S ∧ y x j = x₀ j ∧ R (t x,y x) = x

theorem section_chart {S : Set (ℝ × E)} (so : IsOpen S) {x₀ : E} (base : ((0:ℝ),x₀) ∈ S)
    {R : ℝ × E → E} (sr : ContDiffOn ℝ ord R S) (init : ∀ y, (0,y) ∈ S → R (0,y) = y)
    {w : E} (ode : HasDerivAt (fun t : ℝ => R (t,x₀)) w 0) (j : Fin 4) (nonzero : w j ≠ 0) :
    SectionChart R x₀ j S := by
  let L : E →L[ℝ] ℝ := (w j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j
  let t (x : E) := L (x-x₀)
  let y (x : E) := x - t x • w
  let C (x : E) := (t x,y x)
  let M : E →L[ℝ] ℝ × E := L.prod ((ContinuousLinearMap.id ℝ E) - L.smulRight w)
  have dt (x : E) : HasFDerivAt t L x := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  have dC (x : E) : HasFDerivAt C M x := (dt x).prodMk ((hasFDerivAt_id x).sub ((dt x).smul_const w))
  have st : ContDiff ℝ ord t := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have sy : ContDiff ℝ ord y := contDiff_id.sub (st.smul contDiff_const)
  have sc : ContDiff ℝ ord C := st.prodMk sy
  have tc : t x₀ = 0 := by simp [t]
  have yc : y x₀ = x₀ := by simp [y,tc]
  have ctr : C x₀ = (0,x₀) := Prod.ext tc yc
  let Q := C ⁻¹' S
  let B := R ∘ C
  have qo : IsOpen Q := so.preimage sc.continuous
  have ok : x₀ ∈ Q := by change C x₀ ∈ S; rw [ctr]; exact base
  have reg : ContDiffOn ℝ ord B Q := sr.comp sc.contDiffOn fun _ h => h
  have r0 := ((sr.contDiffAt (so.mem_nhds base)).differentiableAt (by simp [ord])).hasFDerivAt
  have c0 : HasDerivAt (fun t : ℝ => (t,x₀)) (1,0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x₀)
  have col := (r0.comp_hasDerivAt 0 c0).unique ode
  let N := ContinuousLinearMap.inr ℝ ℝ E
  have sl : (fun z : E => z) =ᶠ[𝓝 x₀] (fun z : E => R (0,z)) := by
    filter_upwards [N.continuous.continuousAt.tendsto (so.mem_nhds base)] with z hz
    exact (init z hz).symm
  have ds := ((r0.comp x₀ N.hasFDerivAt).congr_of_eventuallyEq sl).unique (hasFDerivAt_id x₀)
  have pos : HasFDerivAt B (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x₀ := by
    have g := ((sr.contDiffAt (so.mem_nhds (show C x₀ ∈ S from ok))).differentiableAt (by simp [ord])).hasFDerivAt
    apply (g.comp x₀ (dC x₀)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ R (C x₀) (L v,v-L v • w) = v
    rw [ctr]
    have s (a : E) : fderiv ℝ R (0,x₀) (0,a) = a := congrArg (fun D : E →L[ℝ] E => D a) ds
    have split : (L v,v-L v • w) = (L v) • ((1,0) : ℝ × E) + (0,v-L v • w) := by ext <;> simp
    rw [split,map_add,map_smul,col,s]; abel
  obtain ⟨U,b,uo,bU,bc,sb,back⟩ :=
    LocalFlow.inverse_on_open qo reg ok (ContinuousLinearEquiv.refl ℝ E) pos
  have center : B x₀ = x₀ := by change R (C x₀) = x₀; rw [ctr,init _ base]
  rw [center] at bU bc
  refine ⟨U,t ∘ b,y ∘ b,uo,bU,st.comp_contDiffOn sb,sy.comp_contDiffOn sb,
    (congrArg t bc).trans tc,(congrArg y bc).trans yc,?_⟩
  intro x hx
  obtain ⟨inside,equation,_⟩ := back x hx
  refine ⟨inside,?_,equation⟩
  change b x j - ((w j)⁻¹ * (b x j-x₀ j)) * w j = x₀ j
  field_simp

/-- For the actual determinant field, the characteristic rays from the compatible
initial hyperplane cover an open physical neighborhood with smooth time and footpoint. -/
theorem geometric_chart {Ω : Set E} (op : IsOpen Ω) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {x₀ : E} (hx : x₀ ∈ Ω) (ξ : X) (char : energy G (x₀,ξ) = 0)
    (simple : gradient (principalCoefficient G x₀,ξ) ≠ 0) :
    ∃ (j : Fin 4) (B : Set E) (P : E → X) (T : ℝ) (ray : ℝ × E → PhaseSpace),
      IsOpen B ∧ x₀ ∈ B ∧ B ⊆ Ω ∧ 0 < T ∧ ContDiffOn ℝ ord P B ∧ P x₀ = ξ ∧
      ContDiffOn ℝ ord ray (Ioo (-T) T ×ˢ B) ∧
      SectionChart (fun z => (ray z).1) x₀ j (Ioo (-T) T ×ˢ B) ∧ ∀ y ∈ B,
      (∀ v : E, v j = 0 → P y ⬝ᵥ v = ξ ⬝ᵥ v) ∧ ray (0,y) = (y,P y) ∧
      ∀ t ∈ Ioo (-T) T, (ray (t,y)).1 ∈ Ω ∧ energy G (ray (t,y)) = 0 ∧
        HasDerivAt (fun s : ℝ => ray (s,y)) (field (energy G) (ray (t,y))) t := by
  obtain ⟨j,B,P,δ,T,ray,bo,xb,sub,sP,initial,hd,hT,sr,prop⟩ := PhaseRays.family op hg piv hx ξ char simple
  have h0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have info := prop x₀ xb
  let w := (field (energy G) (ray (0,x₀))).1
  have speed : w = gradient (principalCoefficient G x₀,P x₀) := by
    dsimp [w]; rw [info.2.2.1]; exact position_speed op hg piv hx _
  have nz : w j ≠ 0 := by rw [speed]; exact abs_pos.mp (hd.trans info.2.1)
  have ode : HasDerivAt (fun t : ℝ => (ray (t,x₀)).1) w 0 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt _ (info.2.2.2 _ h0).2.2
  have proj : ContDiffOn ℝ ord (fun z => (ray z).1) (Ioo (-T) T ×ˢ B) :=
    contDiffOn_fst.comp sr (fun _ _ => mem_univ _)
  refine ⟨j,B,P,T,ray,bo,xb,sub,hT,sP,initial,sr,?_,fun y hy => ⟨(prop y hy).1,(prop y hy).2.2⟩⟩
  exact section_chart (isOpen_Ioo.prod bo) ⟨h0,xb⟩ proj
    (fun y h => congrArg Prod.fst (prop y h.2).2.2.1) ode j nz

end
end Conformal49.PhaseCoordinates
