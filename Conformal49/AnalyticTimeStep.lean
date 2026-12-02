import Conformal49.CKNormalForm
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The first Cauchy--Kowalevski step for the actual ten equations. Starting from
the position and velocity as analytic functions on the spatial slice, construct
a polynomial in time whose second time derivatives solve every row there. -/
namespace Conformal49.AnalyticTimeStep
open CKNormalForm
open Schlafli.FourDimAnalyticSlice (part part_analytic)
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev World := Fin 4 → ℝ
abbrev Fields := Fin 10 → Space → ℝ
abbrev Input := I → I → World → ℝ

def includeSlice (x : Space) : World := fun i =>
  if h : i.val < 3 then x ⟨i.val,h⟩ else 0

def first (u v : Space → ℝ) (i : I) (x : Space) : ℝ :=
  if h : i.val < 3 then part ⟨i.val,h⟩ u x else v x

def jets (u v : Fields) (g : Input) (x : Space) : Jet ℝ where
  u := u 9 x
  du i := first (u 9) (v 9) i x
  ddu a i := part a (first (u 9) (v 9) i) x
  dF i l := first (u l.castSucc) (v l.castSucc) i x
  ddF a i l := part a (first (u l.castSucc) (v l.castSucc) i) x
  g i j := g i j (includeSlice x)
  dg i j k := part k (g i j) (includeSlice x)
  ddg i j k l := part k (part l (g i j)) (includeSlice x)

theorem analytic_slice (x : Space) : AnalyticAt ℝ includeSlice x := by
  apply analyticAt_pi_iff.mpr
  intro i
  unfold includeSlice
  split
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) _).analyticAt x
  · exact analyticAt_const

private theorem analytic_first {u v : Space → ℝ} {x : Space}
    (hu : AnalyticAt ℝ u x) (hv : AnalyticAt ℝ v x) (i : I) :
    AnalyticAt ℝ (first u v i) x := by
  unfold first
  split
  · exact part_analytic hu
  · exact hv

def acceleration (u v : Fields) (g : Input) (x : Space) := solve (jets u v g x)

theorem acceleration_analytic {u v : Fields} {g : Input} {x : Space}
    (hu : ∀ l, AnalyticAt ℝ (u l) x) (hv : ∀ l, AnalyticAt ℝ (v l) x)
    (hg : ∀ i j, AnalyticAt ℝ (g i j) (includeSlice x))
    (hd : regularMatrix (rows (jets u v g x))) :
    AnalyticAt ℝ (acceleration u v g) x := by
  apply solve_analytic
  · exact hu 9
  · exact analytic_first (hu 9) (hv 9)
  · exact fun a i => part_analytic (analytic_first (hu 9) (hv 9) i)
  · exact fun i l => analytic_first (hu l.castSucc) (hv l.castSucc) i
  · exact fun a i l => part_analytic (analytic_first (hu l.castSucc) (hv l.castSucc) i)
  · exact fun i j => (hg i j).comp (analytic_slice x)
  · exact fun i j k => (part_analytic (i := k) (hg i j)).comp (analytic_slice x)
  · exact fun i j k l => (part_analytic (i := k) (part_analytic (i := l) (hg i j))).comp (analytic_slice x)
  · exact hd

def quad (p v a t : ℝ) := p + v*t + a/2*t^2

theorem deriv_quad (p v a t : ℝ) : deriv (quad p v a) t = v+a*t := by
  have h := ((hasDerivAt_const t p).add ((hasDerivAt_id t).const_mul v)).add
    (((hasDerivAt_id t).pow 2).const_mul (a/2))
  convert h.deriv using 1
  simp [quad]
  ring

theorem deriv2_quad (p v a : ℝ) : deriv (deriv (quad p v a)) 0 = a := by
  have e : deriv (quad p v a) = fun t => v + a*t := funext (deriv_quad p v a)
  rw [e]
  simpa using ((hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).const_mul a)).deriv

def extend (u v : Fields) (g : Input) (l : Fin 10) (z : Space × ℝ) : ℝ :=
  quad (u l z.1) (v l z.1) (acceleration u v g z.1 l) z.2

theorem extend_analytic {u v : Fields} {g : Input} {x : Space} (t : ℝ)
    (hu : ∀ l, AnalyticAt ℝ (u l) x) (hv : ∀ l, AnalyticAt ℝ (v l) x)
    (hg : ∀ i j, AnalyticAt ℝ (g i j) (includeSlice x))
    (hd : regularMatrix (rows (jets u v g x))) (l : Fin 10) :
    AnalyticAt ℝ (extend u v g l) (x,t) := by
  have fstA : AnalyticAt ℝ (fun z : Space × ℝ => z.1) (x,t) :=
    (ContinuousLinearMap.fst ℝ Space ℝ).analyticAt (x,t)
  have sndA : AnalyticAt ℝ (fun z : Space × ℝ => z.2) (x,t) :=
    (ContinuousLinearMap.snd ℝ Space ℝ).analyticAt (x,t)
  have ha : AnalyticAt ℝ (fun y : Space => acceleration u v g y l) x := by
    have total : AnalyticAt ℝ (acceleration u v g) x := acceleration_analytic hu hv hg hd
    exact (analyticAt_pi_iff.mp total) l
  have hacc : AnalyticAt ℝ (fun z : Space × ℝ => acceleration u v g z.1 l) (x,t) :=
    AnalyticAt.comp' (g := fun y : Space => acceleration u v g y l)
      (f := fun z : Space × ℝ => z.1) (x := (x,t)) ha fstA
  have posA : AnalyticAt ℝ (fun z : Space × ℝ => u l z.1) (x,t) :=
    AnalyticAt.comp' (g := u l) (f := fun z : Space × ℝ => z.1) (x := (x,t)) (hu l) fstA
  have velA : AnalyticAt ℝ (fun z : Space × ℝ => v l z.1) (x,t) :=
    AnalyticAt.comp' (g := v l) (f := fun z : Space × ℝ => z.1) (x := (x,t)) (hv l) fstA
  unfold extend quad
  exact (posA.add (velA.mul sndA)).add
    ((hacc.div (analyticAt_const (v := (2 : ℝ))) (by norm_num)).mul (sndA.pow 2))

theorem extend_time (u v : Fields) (g : Input) (l : Fin 10) (x : Space) :
    (fun t : ℝ => extend u v g l (x,t)) =
      quad (u l x) (v l x) (acceleration u v g x l) := rfl

/-- Position, velocity, and the genuine second time derivatives along the whole
regular part of the slice. No Cauchy--Kowalevski existence theorem is assumed. -/
theorem initial_equations (u v : Fields) (g : Input) (x : Space)
    (hd : regularMatrix (rows (jets u v g x))) :
    (∀ l, extend u v g l (x,0) = u l x) ∧
    (∀ l, deriv (fun t => extend u v g l (x,t)) 0 = v l x) ∧
    (rows (jets u v g x)).mulVec (fun l =>
      deriv (deriv (fun t => extend u v g l (x,t))) 0) = rhs (jets u v g x) := by
  refine ⟨fun l => by simp [extend,quad], fun l => ?_, ?_⟩
  · rw [extend_time, deriv_quad]
    ring
  · simp_rw [extend_time, deriv2_quad]
    exact solve_equations _ hd

end
end Conformal49.AnalyticTimeStep
