import Schlafli.ThreeParameterMap
import Schlafli.ParameterVariation
import Mathlib.Tactic.Linarith

namespace Schlafli.ThreeNewtonRemainder
open ParameterVariation
noncomputable section

abbrev Row := T × N
def rows (U : T → T) (V : T → N) (x e : T) : Row :=
  (fderiv ℝ U x e, fderiv ℝ V x e)

def quad (s : ℝ) (p q : Row) : ℝ := dot p.2 q.2 + s*dot p.1 q.1
def first (s : ℝ) (e f : T) (p q h k : Row) : ℝ :=
  dot e k.1+dot h.1 f+quad s h q+quad s p k
def linearized (s w b : ℝ) (e f : T) (p q h k : Row) : ℝ :=
  b*(dot e f+s*finite s e f p.1 q.1 p.2 q.2)+(1+s*w)*first s e f p q h k
def remainder (s w b : ℝ) (e f : T) (p q h k : Row) : ℝ :=
  (1+s*w+s*b)*quad s h k + s*b*first s e f p q h k

theorem first_variation (s w b : ℝ) (e f : T) (p q h k : Row) :
    HasDerivAt (fun t : ℝ => normalized s (w+t*b) e f
      (fun i => p.1 i+t*h.1 i) (fun i => q.1 i+t*k.1 i)
      (fun i => p.2 i+t*h.2 i) (fun i => q.2 i+t*k.2 i))
      (linearized s w b e f p q h k) 0 := by
  convert joint_variation s w 0 b e f p.1 q.1 h.1 k.1 p.2 q.2 h.2 k.2 using 1
  · simp
  · unfold linearized first quad
    ring

private theorem dot_add_left {n : ℕ} (a b c : Fin n → ℝ) :
    dot (a+b) c = dot a c + dot b c := by
  simp [dot,add_mul,Finset.sum_add_distrib]
private theorem dot_add_right {n : ℕ} (a b c : Fin n → ℝ) :
    dot a (b+c) = dot a b + dot a c := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem exact_update (s w b : ℝ) (e f : T) (p q h k : Row) :
    normalized s (w+b) e f (p.1+h.1) (q.1+k.1) (p.2+h.2) (q.2+k.2) =
    normalized s w e f p.1 q.1 p.2 q.2 + linearized s w b e f p q h k +
      remainder s w b e f p q h k := by
  simp only [normalized, finite, linearized, first, remainder, quad,dot_add_left,dot_add_right]
  ring

private theorem reduced_eq (s : ℝ) (w : T → ℝ) (U : T → T) (V : T → N) (x e f : T) :
    ThreeParameterMap.reducedMap s U V w x e f =
      normalized s (w x) e f (rows U V x e).1 (rows U V x f).1
        (rows U V x e).2 (rows U V x f).2 :=
  (same_reduced _ _ _ _ _ _ _ _).symm

theorem actual_variation {U A : T → T} {V B : T → N} {x : T}
    (hU : DifferentiableAt ℝ U x) (hA : DifferentiableAt ℝ A x)
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    (s : ℝ) (w b : T → ℝ) (e f : T) :
    HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s (fun y => U y+t • A y)
      (fun y => V y+t • B y) (fun y => w y+t*b y) x e f)
      (linearized s (w x) (b x) e f (rows U V x e) (rows U V x f) (rows A B x e) (rows A B x f)) 0 := by
  apply (first_variation s (w x) (b x) e f (rows U V x e) (rows U V x f)
    (rows A B x e) (rows A B x f)).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  have hu := (hU.hasFDerivAt.add (hA.hasFDerivAt.const_smul t)).fderiv
  have hv := (hV.hasFDerivAt.add (hB.hasFDerivAt.const_smul t)).fderiv
  dsimp only
  rw [reduced_eq]
  simp only [rows,hu,hv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem actual_update {U A : T → T} {V B : T → N} {x : T}
    (hU : DifferentiableAt ℝ U x) (hA : DifferentiableAt ℝ A x)
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    (s : ℝ) (w b : T → ℝ) (e f : T) :
    ThreeParameterMap.reducedMap s (U+A) (V+B) (w+b) x e f =
      ThreeParameterMap.reducedMap s U V w x e f +
        linearized s (w x) (b x) e f (rows U V x e) (rows U V x f) (rows A B x e) (rows A B x f) +
        remainder s (w x) (b x) e f (rows U V x e) (rows U V x f) (rows A B x e) (rows A B x f) := by
  rw [reduced_eq, reduced_eq]
  have hu : fderiv ℝ (U+A) x = fderiv ℝ U x + fderiv ℝ A x := (hU.hasFDerivAt.add hA.hasFDerivAt).fderiv
  have hv : fderiv ℝ (V+B) x = fderiv ℝ V x + fderiv ℝ B x := (hV.hasFDerivAt.add hB.hasFDerivAt).fderiv
  simpa only [rows,hu,hv,ContinuousLinearMap.add_apply,Pi.add_apply] using
    exact_update s (w x) (b x) e f (rows U V x e) (rows U V x f) (rows A B x e) (rows A B x f)

def entryBound {n : ℕ} (a : Fin n → ℝ) (M : ℝ) := ∀ i, |a i| ≤ M
def rowBound (p : Row) (M : ℝ) := entryBound p.1 M ∧ entryBound p.2 M

private theorem dot_bound {n : ℕ} {a b : Fin n → ℝ} {A B : ℝ}
    (ha : entryBound a A) (hb : entryBound b B) :
    |dot a b| ≤ n*(A*B) := by
  calc
    _ ≤ ∑ i, |a i*b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
    _ = _ := by simp

private theorem quad_bound {s A B : ℝ} (hs : |s| ≤ 1)
    {p q : Row} (hp : rowBound p A) (hq : rowBound q B) :
    |quad s p q| ≤ 5*(A*B) := by
  calc
    _ ≤ |dot p.2 q.2|+|s*dot p.1 q.1| := abs_add_le _ _
    _ ≤ |dot p.2 q.2|+1*|dot p.1 q.1| := by rw [abs_mul]; gcongr
    _ ≤ _ := by
      have h2 := dot_bound hp.2 hq.2
      have h3 := dot_bound hp.1 hq.1
      norm_num at h2 h3
      linarith

theorem remainder_bound {s w b M δ : ℝ} (hs : |s| ≤ 1) (hw : |w| ≤ M)
    (hb : |b| ≤ δ) (hd : δ ≤ 1) {e f : T} (he : entryBound e 1) (hf : entryBound f 1)
    {p q h k : Row} (hp : rowBound p M) (hq : rowBound q M)
    (hh : rowBound h δ) (hk : rowBound k δ) :
    |remainder s w b e f p q h k| ≤ (16+15*M)*δ^2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hw
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hb
  have sw : |s*w| ≤ M := by simpa [abs_mul] using mul_le_mul hs hw (abs_nonneg w) zero_le_one
  have sb : |s*b| ≤ δ := by simpa [abs_mul] using mul_le_mul hs hb (abs_nonneg b) zero_le_one
  have pref : |1+s*w+s*b| ≤ 2+M := by
    have ht := abs_add_le (1+s*w) (s*b)
    have ha := abs_add_le 1 (s*w)
    rw [abs_one] at ha
    linarith
  have l : |first s e f p q h k| ≤ (6+10*M)*δ := by
    have h1 := dot_bound he hk.1
    have h2 := dot_bound hh.1 hf
    norm_num at h1 h2
    have h3 := quad_bound hs hh hq
    have h4 := quad_bound hs hp hk
    unfold first
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (|dot e k.1|+|dot h.1 f|+|quad s h q|)+|quad s p k| := by
        linarith [abs_add_le (dot e k.1) (dot h.1 f), abs_add_le (dot e k.1+dot h.1 f) (quad s h q)]
      _ ≤ _ := by linarith
  unfold remainder
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2+M)*(5*(δ*δ))+δ*((6+10*M)*δ) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul pref (quad_bound hs hh hk) (abs_nonneg _) (by linarith))
        (mul_le_mul sb l (abs_nonneg _) hδ)
    _ = _ := by ring

/-- Target may be any bilinear entry. A solution of its actual linearized row
leaves a quadratic defect. One pair of unit coordinate vectors picks any
of the six symmetric matrix entries; the constant is common to all pairs. -/
theorem corrected_metric_defect {U A : T → T} {V B : T → N} {x e f : T}
    (hU : DifferentiableAt ℝ U x) (hA : DifferentiableAt ℝ A x)
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    {s M δ target : ℝ} (hs : |s| ≤ 1) (w b : T → ℝ) (hw : |w x| ≤ M)
    (hb : |b x| ≤ δ) (hd : δ ≤ 1) (he : entryBound e 1) (hf : entryBound f 1)
    (hp : rowBound (rows U V x e) M) (hq : rowBound (rows U V x f) M)
    (hh : rowBound (rows A B x e) δ) (hk : rowBound (rows A B x f) δ)
    (solve : linearized s (w x) (b x) e f (rows U V x e) (rows U V x f)
      (rows A B x e) (rows A B x f) = target-ThreeParameterMap.reducedMap s U V w x e f) :
    |ThreeParameterMap.reducedMap s (U+A) (V+B) (w+b) x e f -target| ≤ (16+15*M)*δ^2 := by
  rw [actual_update hU hA hV hB, solve]
  convert remainder_bound hs hw hb hd he hf hp hq hh hk using 2; ring

theorem physical_gram_defect {U A : T → T} {V B : T → N} {x e f : T}
    (hU : DifferentiableAt ℝ U x) (hA : DifferentiableAt ℝ A x)
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    {s M δ target : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (w b : T → ℝ) (hw : |w x| ≤ M)
    (hb : |b x| ≤ δ) (hd : δ ≤ 1) (he : entryBound e 1) (hf : entryBound f 1)
    (hp : rowBound (rows U V x e) M) (hq : rowBound (rows U V x f) M)
    (hh : rowBound (rows A B x e) δ) (hk : rowBound (rows A B x f) δ)
    (solve : linearized s (w x) (b x) e f (rows U V x e) (rows U V x f)
      (rows A B x e) (rows A B x f) = target-ThreeParameterMap.reducedMap s U V w x e f) :
    |(1+s*(w+b) x)*ThreeParameterMap.inducedGram
      (ThreeParameterMap.map5 s (U+A) (V+B)) x e f -
      (ThreePolynomialSeed.dot e f+s*target)| ≤ s*((16+15*M)*δ^2) := by
  have hraw := ThreeParameterMap.actual_gram (U := U+A) (V := V+B) hs.1 (w+b) (hU.add hA) (hV.add hB) e f
  rw [hraw]
  rw [show ThreePolynomialSeed.dot e f+s*ThreeParameterMap.reducedMap s (U+A) (V+B) (w+b) x e f -
        (ThreePolynomialSeed.dot e f+s*target) =
        s*(ThreeParameterMap.reducedMap s (U+A) (V+B) (w+b) x e f-target) by ring,
      abs_mul,abs_of_nonneg hs.1]
  exact mul_le_mul_of_nonneg_left (corrected_metric_defect hU hA hV hB
    (by simpa [abs_of_nonneg hs.1] using hs.2) w b hw hb hd he hf hp hq hh hk solve) hs.1

#print axioms first_variation
#print axioms actual_variation
#print axioms actual_update
#print axioms corrected_metric_defect
#print axioms physical_gram_defect
end
end Schlafli.ThreeNewtonRemainder
