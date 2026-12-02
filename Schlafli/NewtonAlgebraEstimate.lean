import Schlafli.ThreeNewtonRemainder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Schlafli.NewtonAlgebraEstimate

variable {R : Type*} [CommRing R]

/-- A product estimate with any Sobolev multiplication constant can be put
in this form by multiplying its norm by that constant. No normalization at
the constant function 1 is required. -/
structure Gauge (R : Type*) [CommRing R] where
  size : R → ℝ
  zero : size 0 = 0
  nonneg : ∀ x, 0 ≤ size x
  add : ∀ x y, size (x+y) ≤ size x + size y
  mul : ∀ x y, size (x*y) ≤ size x * size y

def scaledGauge (N : R → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h0 : N 0 = 0) (hn : ∀ x, 0 ≤ N x)
    (ha : ∀ x y, N (x+y) ≤ N x+N y)
    (hm : ∀ x y, N (x*y) ≤ K*(N x*N y)) : Gauge R where
  size x := K*N x
  zero := by simp [h0]
  nonneg x := mul_nonneg hK (hn x)
  add x y := by simpa [mul_add] using mul_le_mul_of_nonneg_left (ha x y) hK
  mul x y := by
    calc
      K*N (x*y) ≤ K*(K*(N x*N y)) := mul_le_mul_of_nonneg_left (hm x y) hK
      _ = _ := by ring

abbrev Row (R : Type*) := (Fin 3 → R) × (Fin 2 → R)
def dot {n : ℕ} (x y : Fin n → R) : R := ∑ i, x i*y i
def quad (s : R) (p q : Row R) := dot p.2 q.2 + s*dot p.1 q.1
def first (s : R) (e f : Fin 3 → R) (p q h k : Row R) :=
  dot e k.1 + dot h.1 f + quad s h q + quad s p k
def rem (s w b : R) (e f : Fin 3 → R) (p q h k : Row R) :=
  (1+s*w+s*b)*quad s h k + s*b*first s e f p q h k

def base (s : R) (e f : Fin 3 → R) (p q : Row R) :=
  dot e q.1 + dot p.1 f + quad s p q
def metricEntry (s w : R) (e f : Fin 3 → R) (p q : Row R) :=
  w*dot e f+(1+s*w)*base s e f p q
def differential (s w b : R) (e f : Fin 3 → R) (p q h k : Row R) :=
  b*(dot e f+s*base s e f p q)+(1+s*w)*first s e f p q h k

private theorem add_left {n : ℕ} (a b c : Fin n → R) :
    dot (a+b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]
private theorem add_right {n : ℕ} (a b c : Fin n → R) :
    dot a (b+c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem exact_update (s w b : R) (e f : Fin 3 → R) (p q h k : Row R) :
    metricEntry s (w+b) e f (p+h) (q+k) =
    metricEntry s w e f p q + differential s w b e f p q h k + rem s w b e f p q h k := by
  simp only [metricEntry,base,quad,differential,rem,first, Prod.fst_add,Prod.snd_add,
    add_left,add_right]
  ring

def bound (G : Gauge R) {n : ℕ} (x : Fin n → R) (a : ℝ) := ∀ i, G.size (x i) ≤ a
def rowBound (G : Gauge R) (p : Row R) (M : ℝ) := bound G p.1 M ∧ bound G p.2 M

private theorem sum_bound (G : Gauge R) {ι : Type*} (t : Finset ι) (f : ι → R) :
    G.size (∑ i ∈ t, f i) ≤ ∑ i ∈ t, G.size (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.zero]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (G.add _ _).trans (add_le_add_left ih _)

private theorem dot_bound (G : Gauge R) {n : ℕ} {x y : Fin n → R} {a b : ℝ}
    (ha : 0 ≤ a) (hx : bound G x a) (hy : bound G y b) :
    G.size (dot x y) ≤ n*(a*b) := by
  calc
    _ ≤ ∑ i, G.size (x i*y i) := sum_bound G _ _
    _ ≤ ∑ _i : Fin n, a*b := Finset.sum_le_sum (fun i _ =>
      (G.mul _ _).trans (mul_le_mul (hx i) (hy i) (G.nonneg _) ha))
    _ = _ := by simp

private theorem quad_bound (G : Gauge R) (s : R) {a b S : ℝ}
    {x y : Row R} (ha : 0 ≤ a) (hs : G.size s ≤ S)
    (hx : rowBound G x a) (hy : rowBound G y b) :
    G.size (quad s x y) ≤ (2+3*S)*(a*b) := by
  have h2 := dot_bound G ha hx.2 hy.2
  have h3 := dot_bound G ha hx.1 hy.1
  norm_num at h2 h3
  have hmul := (G.mul s _).trans (mul_le_mul hs h3 (G.nonneg _) ((G.nonneg _).trans hs))
  calc
    _ ≤ _ := G.add _ _
    _ ≤ 2*(a*b) + S*(3*(a*b)) := add_le_add h2 hmul
    _ = _ := by ring

/-- All factors can be smooth functions on the same ball, with size given
by a rescaled Sobolev norm. The upper bound on the correction is arbitrary
and fixed throughout a guarded run. -/
theorem bounded_remainder (G : Gauge R) {s w b : R} {e f : Fin 3 → R}
    {p q h k : Row R} {S J M δ D : ℝ}
    (hs : G.size s ≤ S) (hj : G.size 1 ≤ J) (hw : G.size w ≤ M)
    (hb : G.size b ≤ δ) (hd : δ ≤ D)
    (he : bound G e J) (hf : bound G f J)
    (hp : rowBound G p M) (hq : rowBound G q M)
    (hh : rowBound G h δ) (hk : rowBound G k δ) :
    G.size (rem s w b e f p q h k) ≤
      ((J+S*M+S*D)*(2+3*S)+S*(6*J+2*(2+3*S)*M))*δ^2 := by
  have hS := (G.nonneg _).trans hs
  have hJ := (G.nonneg _).trans hj
  have hM := (G.nonneg _).trans hw
  have hδ := (G.nonneg _).trans hb
  have hD := hδ.trans hd
  have sw := (G.mul s w).trans (mul_le_mul hs hw (G.nonneg _) hS)
  have sb := (G.mul s b).trans (mul_le_mul hs hb (G.nonneg _) hS)
  have pref : G.size (1+s*w+s*b) ≤ J+S*M+S*D := by
    exact (G.add _ _).trans (add_le_add ((G.add _ _).trans (add_le_add hj sw))
      (sb.trans (mul_le_mul_of_nonneg_left hd hS)))
  have l1 := dot_bound G hJ he hk.1
  have l2 := dot_bound G hδ hh.1 hf
  norm_num at l1 l2
  have l3 := quad_bound G s hδ hs hh hq
  have l4 := quad_bound G s hM hs hp hk
  have l : G.size (first s e f p q h k) ≤ (6*J+2*(2+3*S)*M)*δ := by
    calc
      _ ≤ (((G.size (dot e k.1)+G.size (dot h.1 f))+G.size (quad s h q))+G.size (quad s p k)) :=
        (G.add _ _).trans (add_le_add_right ((G.add _ _).trans (add_le_add_right (G.add _ _) _)) _)
      _ ≤ _ := by linarith
  have qhk := quad_bound G s hδ hs hh hk
  calc
    _ ≤ _ := G.add _ _
    _ ≤ (J+S*M+S*D)*((2+3*S)*(δ*δ))+(S*δ)*((6*J+2*(2+3*S)*M)*δ) :=
      add_le_add ((G.mul _ _).trans (mul_le_mul pref qhk (G.nonneg _) (by positivity)))
        ((G.mul _ _).trans (mul_le_mul sb l (G.nonneg _) (by positivity)))
    _ = _ := by ring

section Evaluation
open ParameterVariation

/-- Evaluation on the ball is a ring homomorphism on smooth fields. Thus the
function-ring remainder above is literally the metric remainder evaluated
at each point, including the derivatives of the updated physical map. -/
private theorem eval_dot (ev : R →+* ℝ) {n : ℕ} (p q : Fin n → R) :
    ev (dot p q) = ParameterVariation.dot (fun i => ev (p i)) (fun i => ev (q i)) := by
  simp [dot,ParameterVariation.dot]

def evalRow (ev : R →+* ℝ) (p : Row R) : ThreeNewtonRemainder.Row :=
  (fun i => ev (p.1 i), fun i => ev (p.2 i))

theorem eval_remainder (ev : R →+* ℝ) (s w b : R) (e f : Fin 3 → R) (p q h k : Row R) :
    ev (rem s w b e f p q h k) =
      ThreeNewtonRemainder.remainder (ev s) (ev w) (ev b)
        (fun i => ev (e i)) (fun i => ev (f i))
        (evalRow ev p) (evalRow ev q) (evalRow ev h) (evalRow ev k) := by
  simp only [rem,first,quad,ThreeNewtonRemainder.remainder,ThreeNewtonRemainder.first,
    ThreeNewtonRemainder.quad,evalRow,map_add,map_mul,map_one,eval_dot]

theorem eval_actual_defect (ev : R →+* ℝ) (s w b : R)
    (e f : Fin 3 → R) (p q h k : Row R)
    {U A : T → T} {V B : T → N} {W c : T → ℝ} {x : T}
    (hU : DifferentiableAt ℝ U x) (hA : DifferentiableAt ℝ A x)
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    (hw : ev w = W x) (hc : ev b = c x)
    (hp : evalRow ev p = ThreeNewtonRemainder.rows U V x (fun i => ev (e i)))
    (hq : evalRow ev q = ThreeNewtonRemainder.rows U V x (fun i => ev (f i)))
    (hh : evalRow ev h = ThreeNewtonRemainder.rows A B x (fun i => ev (e i)))
    (hk : evalRow ev k = ThreeNewtonRemainder.rows A B x (fun i => ev (f i))) :
    ev (rem s w b e f p q h k) =
      ThreeParameterMap.reducedMap (ev s) (U+A) (V+B) (W+c) x (fun i => ev (e i)) (fun i => ev (f i)) -
      ThreeParameterMap.reducedMap (ev s) U V W x (fun i => ev (e i)) (fun i => ev (f i)) -
      ThreeNewtonRemainder.linearized (ev s) (W x) (c x) (fun i => ev (e i)) (fun i => ev (f i))
        (evalRow ev p) (evalRow ev q) (evalRow ev h) (evalRow ev k) := by
  rw [eval_remainder,hw,hc,hp,hq,hh,hk,ThreeNewtonRemainder.actual_update hU hA hV hB]
  ring

end Evaluation

#print axioms eval_actual_defect
#print axioms exact_update
#print axioms bounded_remainder
end Schlafli.NewtonAlgebraEstimate
