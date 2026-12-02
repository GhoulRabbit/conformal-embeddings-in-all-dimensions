import Conformal49.LocalFlow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Solve a smooth inhomogeneous scalar transport equation on an open spatial neighborhood. -/
namespace Conformal49.TransportBox
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem time_column {Ω : Set (ℝ × E)} (op : IsOpen Ω) {H : ℝ × E → E} {V : E → E}
    (sm : ContDiffOn ℝ ∞ H Ω) (ode : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => H (s,z.2)) (V (H z)) z.1)
    {z : ℝ × E} (hz : z ∈ Ω) : fderiv ℝ H z (1,0) = V (H z) := by
  have d := ((sm.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun s : ℝ => (s,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (d.comp_hasDerivAt_of_eq z.1 l (Prod.eta z)).unique (ode z hz)

private theorem initial_columns {Ω : Set (ℝ × E)} (op : IsOpen Ω) {H : ℝ × E → E} {V : E → E}
    (sm : ContDiffOn ℝ ∞ H Ω) (init : ∀ y, (0,y) ∈ Ω → H (0,y) = y)
    (ode : ∀ z ∈ Ω, HasDerivAt (fun s : ℝ => H (s,z.2)) (V (H z)) z.1)
    {y : E} (hy : ((0:ℝ),y) ∈ Ω) (t : ℝ) (v : E) :
    fderiv ℝ H (0,y) (t,v) = t • V y + v := by
  let D := fderiv ℝ H (0,y)
  have dh := ((sm.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have incl : HasFDerivAt (fun z : E => ((0:ℝ),z)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
  have same : (fun z : E => z) =ᶠ[𝓝 y] fun z => H (0,z) := by
    filter_upwards [incl.continuousAt.tendsto (op.mem_nhds hy)] with z hz
    exact (init z hz).symm
  have dspace := ((dh.comp y incl).congr_of_eventuallyEq same).unique (hasFDerivAt_id y)
  have space : D (0,v) = v := congrArg (fun S : E →L[ℝ] E => S v) dspace
  have time : D (1,0) = V y := (time_column op sm ode hy).trans (congrArg V (init y hy))
  have eqn : (t,v) = t • (((1:ℝ),0) : ℝ × E) + (0,v) := by ext <;> simp
  change D (t,v) = _
  rw [eqn,map_add,map_smul,time,space]

variable [FiniteDimensional ℝ E] [CompleteSpace E] [ProperSpace E]

/-- L supplies any transversal normalized by L(v x₀) = 1. The conclusion is a
smooth field on an open neighborhood, with an arbitrary prescribed value at
the base point and with the transport PDE satisfied everywhere on that neighborhood. -/
theorem local_solution {Ω : Set E} (op : IsOpen Ω) {v : E → E} {k g : E → ℝ}
    (sv : ContDiffOn ℝ ∞ v Ω) (sk : ContDiffOn ℝ ∞ k Ω) (sg : ContDiffOn ℝ ∞ g Ω)
    {x₀ : E} (hx : x₀ ∈ Ω) (L : E →L[ℝ] ℝ) (norm : L (v x₀) = 1) (u₀ : ℝ) :
    ∃ (U : Set E) (u : E → ℝ), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ u U ∧ u x₀ = u₀ ∧
      ∀ x ∈ U, fderiv ℝ u x (v x) + k x * u x = g x := by
  let W (q : E × ℝ) := (v q.1,g q.1 - k q.1 * q.2)
  let S := Ω ×ˢ (univ : Set ℝ)
  have base : (x₀,u₀) ∈ S := ⟨hx,mem_univ _⟩
  have sw : ContDiffOn ℝ ∞ W S :=
    (sv.comp contDiffOn_fst (fun _ h => h.1)).prodMk ((sg.comp contDiffOn_fst (fun _ h => h.1)).sub
      ((sk.comp contDiffOn_fst (fun _ h => h.1)).mul contDiffOn_snd))
  obtain ⟨P,H,po,ctr,hH,init,flow⟩ := LocalFlow.flow_on_open (op.prod isOpen_univ) sw base
  have ode := fun z (h : z ∈ P) => (flow z h).2.2
  let w := v x₀
  let time (x : E) := L (x-x₀)
  let loc (x : E) := x - (time x) • w
  let T (x : E) := (time x,(loc x,u₀))
  let N : E →L[ℝ] ℝ × (E × ℝ) := L.prod (((ContinuousLinearMap.id ℝ E) - L.smulRight w).prod 0)
  have dt (x : E) : HasFDerivAt time L x := by
    apply L.hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const x₀))
  have dT (x : E) : HasFDerivAt T N x :=
    (dt x).prodMk (((hasFDerivAt_id x).sub ((dt x).smul_const w)).prodMk (hasFDerivAt_const _ _))
  have st : ContDiff ℝ ∞ time := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have sT : ContDiff ℝ ∞ T := st.prodMk ((contDiff_id.sub (st.smul contDiff_const)).prodMk contDiff_const)
  have T₀ : T x₀ = (0,(x₀,u₀)) := by simp [T,loc,time]
  have nW : N w = (1,0) := by
    change (L w,(w-L w • w,(0:ℝ))) = _
    rw [show L w = 1 from norm]; simp
  let Q := T ⁻¹' P
  let Z (x : E) := H (T x)
  let B (x : E) := (Z x).1
  let A (x : E) := (Z x).2
  have qo : IsOpen Q := po.preimage sT.continuous
  have q₀ : x₀ ∈ Q := by change T x₀ ∈ P; rw [T₀]; exact ctr
  have z₀ : Z x₀ = (x₀,u₀) := by change H (T x₀) = _; rw [T₀]; exact init _ ctr
  have sZ : ContDiffOn ℝ ∞ Z Q := hH.comp sT.contDiffOn fun _ h => h
  have sB : ContDiffOn ℝ ∞ B Q := contDiffOn_fst.comp sZ (fun _ _ => mem_univ _)
  have sA : ContDiffOn ℝ ∞ A Q := contDiffOn_snd.comp sZ (fun _ _ => mem_univ _)
  have dZ (x : E) (h : x ∈ Q) : HasFDerivAt Z ((fderiv ℝ H (T x)).comp N) x :=
    ((hH.contDiffAt (po.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp x (dT x)
  have dB (x : E) (h : x ∈ Q) := hasFDerivAt_fst.comp x (dZ x h)
  have dA (x : E) (h : x ∈ Q) := hasFDerivAt_snd.comp x (dZ x h)
  have initialJac : HasFDerivAt B (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x₀ := by
    apply (dB x₀ q₀).congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    change ((fderiv ℝ H (T x₀)) (L z,(z-L z • w,0))).1 = z
    rw [T₀,initial_columns po hH init ode ctr]
    change L z • w + (z-L z • w) = z
    abel
  have vel (x : E) (h : x ∈ Q) :
      fderiv ℝ B x w = v (B x) ∧ fderiv ℝ A x w = g (B x) - k (B x) * A x := by
    have path : fderiv ℝ H (T x) (N w) = W (Z x) := nW ▸ time_column po hH ode h
    have bD : fderiv ℝ B x = _ := (dB x h).fderiv
    have aD : fderiv ℝ A x = _ := (dA x h).fderiv
    rw [bD,aD]
    exact ⟨congrArg Prod.fst path,congrArg Prod.snd path⟩
  obtain ⟨U,ψ,uo,yU,ψ₀,sψ,inv⟩ :=
    LocalFlow.inverse_on_open qo sB q₀ (ContinuousLinearEquiv.refl ℝ E) initialJac
  have b₀ : B x₀ = x₀ := congrArg Prod.fst z₀
  rw [b₀] at yU ψ₀
  let u (x : E) := A (ψ x)
  have su : ContDiffOn ℝ ∞ u U := sA.comp sψ (fun z h => (inv z h).1)
  refine ⟨U,u,uo,yU,?_,su,?_,?_⟩
  · intro x h
    obtain ⟨hQ,back,_⟩ := inv x h
    rw [← back]
    exact (flow (T (ψ x)) hQ).2.1.1
  · change A (ψ x₀) = u₀
    rw [ψ₀]; exact congrArg Prod.snd z₀
  · intro x h
    obtain ⟨hQ,back,unit⟩ := inv x h
    have regB := ((sB.contDiffAt (qo.mem_nhds hQ)).differentiableAt (by simp)).hasFDerivAt
    have regA := ((sA.contDiffAt (qo.mem_nhds hQ)).differentiableAt (by simp)).hasFDerivAt
    have regψ := ((sψ.contDiffAt (uo.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
    have same : (fun z : E => z) =ᶠ[𝓝 x] B ∘ ψ := by
      filter_upwards [uo.mem_nhds h] with z hz
      exact (inv z hz).2.1.symm
    have idD := ((regB.comp x regψ).congr_of_eventuallyEq same).unique (hasFDerivAt_id x)
    have image := congrArg (fun D : E →L[ℝ] E => D (v x)) idD
    obtain ⟨d,hd⟩ := unit
    let e := ContinuousLinearEquiv.unitsEquiv ℝ E d
    have ed : e.toContinuousLinearMap = fderiv ℝ B (ψ x) := hd
    obtain ⟨vw,aw⟩ := vel (ψ x) hQ
    rw [back] at vw aw
    have pre : fderiv ℝ ψ x (v x) = w := by
      apply e.injective
      change e.toContinuousLinearMap _ = e.toContinuousLinearMap _
      rw [ed]
      exact image.trans vw.symm
    have du : fderiv ℝ u x = _ := (regA.comp x regψ).fderiv
    rw [du,ContinuousLinearMap.comp_apply,pre,aw]
    change g x - k x * u x + k x * u x = g x
    abel

end
end Conformal49.TransportBox
