import Conformal49.ParameterODE
import Conformal49.RayPrimitive

/-! One fundamental matrix solves every inhomogeneous transport ODE on the
same parameter-and-time domain, including after applying differential operators. -/
namespace Conformal49.FundamentalTransport
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable [ProperSpace P] [CompleteSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [ProperSpace V] [CompleteSpace V]
abbrev End (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

structure Frame (Ω : Set (ℝ × P)) (C : ℝ × P → End V) (p₀ : P) where
  B : Set P
  T : ℝ
  F : ℝ × P → End V
  positive : 0 < T
  openB : IsOpen B
  center : p₀ ∈ B
  inside : Ioo (-T) T ×ˢ B ⊆ Ω
  smooth : ContDiffOn ℝ ∞ F (Ioo (-T) T ×ˢ B)
  invertible : ∀ z ∈ Ioo (-T) T ×ˢ B, IsUnit (F z)
  initial : ∀ p ∈ B, F (0,p) = 1
  time : ∀ t ∈ Ioo (-T) T, ∀ p ∈ B, HasDerivAt (fun s => F (s,p)) (C (t,p) * F (t,p)) t

omit [ProperSpace V] in
theorem exists_frame {Ω : Set (ℝ × P)} (op : IsOpen Ω) {p₀ : P} (hz : ((0:ℝ),p₀) ∈ Ω)
    {C : ℝ × P → End V} (reg : ContDiffOn ℝ ∞ C Ω) : Nonempty (Frame Ω C p₀) := by
  let W (q : (ℝ × P) × End V) := C q.1 * q.2
  have sw : ContDiffOn ℝ ∞ W (Ω ×ˢ univ) :=
    (reg.comp contDiffOn_fst (fun _ h => h.1)).mul contDiffOn_snd
  obtain ⟨T,B,F,hT,bo,pB,sub,sF,ini,de⟩ :=
    ParameterODE.local_solution op hz sw (contDiff_const (c := (1 : End V)))
  have zero : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  let D := Ioo (-T) T ×ˢ B
  have od : IsOpen D := isOpen_Ioo.prod bo
  have ctr : ((0:ℝ),p₀) ∈ D := ⟨zero,pB⟩
  have unit0 : IsUnit (F (0,p₀)) := by rw [ini p₀ pB]; exact isUnit_one
  have un := (sF.continuousOn.continuousAt (od.mem_nhds ctr)).tendsto (Units.isOpen.mem_nhds unit0)
  obtain ⟨J,B',jo,tJ,bo',inB,rect⟩ := mem_nhds_prod_iff'.mp (inter_mem (od.mem_nhds ctr) un)
  obtain ⟨t,ht,ball⟩ := Metric.mem_nhds_iff.mp (jo.mem_nhds tJ)
  have dom : Ioo (-t) t ×ˢ B' ⊆ D ∩ {z | IsUnit (F z)} := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    exact rect ⟨ball (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr hs)),hp⟩
  have zz : (0:ℝ) ∈ Ioo (-t) t := ⟨neg_lt_zero.mpr ht,ht⟩
  refine ⟨⟨B',t,F,ht,bo',inB,fun _ h => sub (dom h).1,sF.mono (fun _ h => (dom h).1),
    fun _ h => (dom h).2,fun p h => ini p (dom (show ((0:ℝ),p) ∈ Ioo (-t) t ×ˢ B' from ⟨zz,h⟩)).1.2,?_⟩⟩
  intro s hs p hp
  have h := (dom (show (s,p) ∈ Ioo (-t) t ×ˢ B' from ⟨hs,hp⟩)).1
  exact de s h.1 p h.2

namespace Frame
variable {Ω : Set (ℝ × P)} {C : ℝ × P → End V} {p₀ : P} (a : Frame Ω C p₀)
def strip := Ioo (-a.T) a.T ×ˢ a.B

def solve (f : P → V) (q : ℝ × P → V) (z : ℝ × P) : V :=
  a.F z (f z.2 + RayPrimitive.primitive (fun w => Ring.inverse (a.F w) (q w)) z)

omit [FiniteDimensional ℝ P] [ProperSpace P] [CompleteSpace P] [FiniteDimensional ℝ V] [ProperSpace V] in
theorem inverse_smooth : ContDiffOn ℝ ∞ (fun z => Ring.inverse (a.F z)) a.strip := by
  intro z hz
  obtain ⟨v,eqn⟩ := a.invertible z hz
  have sinv := contDiffAt_ringInverse (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞)) v
  rw [eqn] at sinv
  exact sinv.comp_contDiffWithinAt z (a.smooth z hz)

omit [CompleteSpace P] [FiniteDimensional ℝ V] [ProperSpace V] in
theorem solve_smooth {f : P → V} {q : ℝ × P → V} (sf : ContDiffOn ℝ ∞ f a.B)
    (sq : ContDiffOn ℝ ∞ q a.strip) : ContDiffOn ℝ ∞ (a.solve f q) a.strip := by
  have h := a.inverse_smooth.clm_apply sq
  have prim := RayPrimitive.smooth_strip a.openB h
  exact a.smooth.clm_apply ((sf.comp contDiffOn_snd (fun _ h => h.2)).add prim)

omit [FiniteDimensional ℝ P] [ProperSpace P] [CompleteSpace P] [FiniteDimensional ℝ V] [ProperSpace V] [CompleteSpace V] in
theorem solve_initial (f : P → V) (q : ℝ × P → V) {p : P} (hp : p ∈ a.B) :
    a.solve f q (0,p) = f p := by simp [solve,RayPrimitive.primitive,a.initial p hp]

omit [CompleteSpace P] [FiniteDimensional ℝ V] [ProperSpace V] in
/-- No shrinkage of this strip occurs when the source or the initial data changes. -/
theorem solve_time (f : P → V) {q : ℝ × P → V} (sq : ContDiffOn ℝ ∞ q a.strip)
    {s : ℝ} {p : P} (hs : s ∈ Ioo (-a.T) a.T) (hp : p ∈ a.B) :
    HasDerivAt (fun t => a.solve f q (t,p)) (C (s,p) (a.solve f q (s,p)) + q (s,p)) s := by
  let z := (s,p)
  have hz : z ∈ a.strip := ⟨hs,hp⟩
  let rhs (w : ℝ × P) := Ring.inverse (a.F w) (q w)
  have sr : ContDiffOn ℝ ∞ rhs a.strip := a.inverse_smooth.clm_apply sq
  have d := (RayPrimitive.time_derivative a.openB sr hz).const_add (f p)
  have sol := (a.time s hs p hp).clm_apply d
  apply sol.congr_deriv
  have id : a.F z (Ring.inverse (a.F z) (q z)) = q z :=
    congrArg (fun L : End V => L (q z)) (Ring.mul_inverse_cancel (a.F z) (a.invertible z hz))
  change C z (a.F z (f p + RayPrimitive.primitive rhs z)) + a.F z (Ring.inverse (a.F z) (q z)) =
    C z (a.F z (f p + RayPrimitive.primitive rhs z)) + q z
  rw [id]

end Frame
end
end Conformal49.FundamentalTransport
