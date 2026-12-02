import Conformal49.LinearFlowStrip
import Conformal49.FundamentalTransport

/-! The fundamental matrix is invertible on the entire prescribed time
interval. Solving the opposite multiplication equation gives a left inverse
at every time, without shrinking the parameter set or the time interval. -/
namespace Conformal49.FullTransportFrame
open Set Filter FundamentalTransport VolterraSegments
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 800000

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable [ProperSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]

def leftAction (C : ℝ × P → End V) (z : ℝ × P) : End (End V) :=
  ContinuousLinearMap.mul ℝ (End V) (C z)

def rightAction (C : ℝ × P → End V) (z : ℝ × P) : End (End V) :=
  -((ContinuousLinearMap.mul ℝ (End V)).flip (C z))

theorem realizes_endpoints {Ω : Set (ℝ × P)} {T : ℝ} {B : Set P} {p₀ : P} (hT : 0 < T)
    (bo : IsOpen B) (hp₀ : p₀ ∈ B) (sub : domain T B ⊆ Ω)
    {C : ℝ × P → End V} (sC : ContDiffOn ℝ ∞ C (domain T B)) :
    ∃ a : Frame Ω C p₀, a.T = T ∧ a.B = B ∧
      a.F = LinearFlowStrip.endpoint (leftAction C) (fun _ => 1) ∧
      EqOn (fun z => Ring.inverse (a.F z))
        (LinearFlowStrip.endpoint (rightAction C) (fun _ => 1)) (domain T B) := by
  let left (z : ℝ × P) := ContinuousLinearMap.mul ℝ (End V) (C z)
  let right (z : ℝ × P) := -((ContinuousLinearMap.mul ℝ (End V)).flip (C z))
  have ml := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := End V) (F := End (End V))
    (n := (∞ : WithTop ℕ∞)) (ContinuousLinearMap.mul ℝ (End V))
  have mr := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := End V) (F := End (End V))
    (n := (∞ : WithTop ℕ∞)) (ContinuousLinearMap.mul ℝ (End V)).flip
  have sl : ContDiffOn ℝ ∞ left (domain T B) := ml.comp_contDiffOn sC
  have sr : ContDiffOn ℝ ∞ right (domain T B) := (mr.comp_contDiffOn sC).neg
  let v (_ : P) : End V := 1
  have sv : ContDiffOn ℝ ∞ v B := contDiffOn_const
  let F := LinearFlowStrip.endpoint left v
  let J := LinearFlowStrip.endpoint right v
  have dF (q : ℝ × P) (hq : q ∈ domain T B) :
      HasDerivAt (fun t => F (t,q.2)) (C q * F q) q.1 :=
    LinearFlowStrip.evolves bo sl sv hq
  have dJ (q : ℝ × P) (hq : q ∈ domain T B) :
      HasDerivAt (fun t => J (t,q.2)) (-(J q * C q)) q.1 :=
    LinearFlowStrip.evolves bo sr sv hq
  have initialF (p : P) : F (0,p) = 1 := LinearFlowStrip.initial left v p
  have initialJ (p : P) : J (0,p) = 1 := LinearFlowStrip.initial right v p
  have inverse (z : ℝ × P) (hz : z ∈ domain T B) : J z * F z = 1 := by
    have deriv (s : ℝ) (hs : s ∈ Ioo (-T) T) :
        HasDerivAt (fun t => J (t,z.2) * F (t,z.2)) 0 s := by
      have hit : (s,z.2) ∈ domain T B := ⟨hs,hz.2⟩
      apply ((dJ _ hit).mul (dF _ hit)).congr_deriv
      simp only [neg_mul,mul_assoc,neg_add_cancel]
    have atZero : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
    have constancy := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (deriv t ht).deriv) hz.1 atZero
    simpa only [initialF,initialJ,one_mul] using constancy
  have unit (z : ℝ × P) (hz : z ∈ domain T B) : IsUnit (F z) := by
    have leftInv : Function.LeftInverse (J z) (F z) := fun x =>
      congrArg (fun L : End V => L x) (inverse z hz)
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨leftInv.injective, (LinearMap.injective_iff_surjective (f := (F z).toLinearMap)).mp leftInv.injective⟩
  refine ⟨⟨B,T,F,hT,bo,hp₀,sub,LinearFlowStrip.smooth bo sl sv,unit,
    fun p _ => initialF p,fun t ht p hp => dF (t,p) ⟨ht,hp⟩⟩,rfl,rfl,rfl,?_⟩
  intro z hz
  change Ring.inverse (F z) = J z
  calc
    _ = (J z * F z) * Ring.inverse (F z) := by rw [inverse z hz,one_mul]
    _ = J z := by rw [mul_assoc,Ring.mul_inverse_cancel (F z) (unit z hz),mul_one]

theorem on_strip {Ω : Set (ℝ × P)} {T : ℝ} {B : Set P} {p₀ : P} (hT : 0 < T)
    (bo : IsOpen B) (hp₀ : p₀ ∈ B) (sub : domain T B ⊆ Ω)
    {C : ℝ × P → End V} (sC : ContDiffOn ℝ ∞ C (domain T B)) :
    ∃ a : Frame Ω C p₀, a.T = T ∧ a.B = B := by
  obtain ⟨a,t,b,_⟩ := realizes_endpoints hT bo hp₀ sub sC
  exact ⟨a,t,b⟩

end
end Conformal49.FullTransportFrame
