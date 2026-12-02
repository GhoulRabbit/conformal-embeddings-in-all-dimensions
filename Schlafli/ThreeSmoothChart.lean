import Schlafli.ThreeMovingPencil
import Schlafli.PivotRegularity

set_option maxHeartbeats 1200000
namespace Schlafli.ThreeSmoothChart
open Matrix ThreeMovingPencil ThreePolynomialEnergy ThreeMovingGeometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {n : WithTop ℕ∞}

private theorem prod_entries {l m r : Type*} [Fintype m]
    (A : E → Matrix l m ℝ) (B : E → Matrix m r ℝ)
    (ha : ∀ i j, ContDiffOn ℝ n (fun x => A x i j) Ω)
    (hb : ∀ i j, ContDiffOn ℝ n (fun x => B x i j) Ω) (i j) :
    ContDiffOn ℝ n (fun x => (A x * B x) i j) Ω := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun a _ => (ha i a).mul (hb a j)

private theorem inv_entries {l : Type*} [Fintype l] [DecidableEq l]
    (A : E → Matrix l l ℝ)
    (ha : ∀ i j, ContDiffOn ℝ n (fun x => A x i j) Ω)
    (det : ∀ x ∈ Ω, 1 < (A x).det) (i j) :
    ContDiffOn ℝ n (fun x => safeInv (A x) i j) Ω := by
  apply (PivotRegularity.inverse_entry_on A ha (fun x hx => by linarith [det x hx]) i j).congr
  intro x hx
  rw [safe_eq _ (det x hx).le]

/-- The very same principal matrix used in the finite-mode energy argument,
with arbitrary smooth dependence on both the geometric jet and direction.
The determinant chart is common to all derivative orders. -/
theorem normalized_on (z : E → Jet) (w : E → Transverse)
    (h₀ : ContDiffOn ℝ n (fun x => (z x).1) Ω)
    (h₁ : ∀ (a : Fin 2) (p q : I), ContDiffOn ℝ n (fun x => (z x).2.1 a p q) Ω)
    (h₂ : ∀ (a : Fin 2) (p q k : I), ContDiffOn ℝ n (fun x => (z x).2.2 a p q k) Ω)
    (hw : ContDiffOn ℝ n w Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot (z x)).det) (ht : ∀ x ∈ Ω, 4 < (time (z x)).det)
    (i j : I) : ContDiffOn ℝ n (fun x => normalized (z x) (w x) i j) Ω := by
  have hm (p q : I) : ContDiffOn ℝ n (fun x => met (z x) p q) Ω := by
    unfold met
    have sumS : ContDiffOn ℝ n (fun x => ∑ k, (z x).2.1 0 p k*(z x).2.1 0 q k) Ω :=
      ContDiffOn.sum fun k _ => (h₁ 0 p k).mul (h₁ 0 q k)
    exact contDiffOn_const.add (h₀.mul (((((h₁ 0 p q).add (h₁ 0 q p)).add
      ((h₁ 1 p 0).mul (h₁ 1 q 0))).add ((h₁ 1 p 1).mul (h₁ 1 q 1))).add (h₀.mul sumS)))
  have hn (p q k : I) : ContDiffOn ℝ n (fun x => normalRow (z x) p q k) Ω := by
    unfold normalRow; split <;> first | exact hm _ _ | exact h₂ _ _ _ _
  have pivotS (p q : Six) : ContDiffOn ℝ n (fun x => pivot (z x) p q) Ω := by
    rcases p with p|p <;> rcases q with q|q
    · exact contDiffOn_const.add (h₀.mul (h₁ 0 p q))
    · change ContDiffOn ℝ n (fun x => if q.val=2 then (0:ℝ) else (z x).2.1 1 p q) Ω
      split <;> first | exact contDiffOn_const | exact h₁ _ _ _
    · exact h₀.mul (h₂ 0 p p q)
    · exact hn p p q
  have remS (p : I) (q : Six) : ContDiffOn ℝ n (fun x => remaining (z x) p q) Ω := by
    rcases q with q|q
    · exact h₀.mul (h₂ 0 _ _ _)
    · exact hn _ _ _
  have coeff := prod_entries (fun x => remaining (z x)) (fun x => safeInv (pivot (z x)))
    remS (inv_entries _ pivotS (fun x hx => by linarith [hp x hx]))
  have rawS (v : E → Point) (hv : ∀ a, ContDiffOn ℝ n (fun x => v x a) Ω) (p q : I) :
      ContDiffOn ℝ n (fun x => raw (z x) (v x) p q) Ω := by
    have ho : ContDiffOn ℝ n (fun x => offTwice (v x) p q) Ω := by
      fin_cases p <;> fin_cases q <;> first | exact contDiffOn_const | exact hv 0 | exact hv 1 | exact hv 2
    exact ho.sub ((contDiffOn_const.mul (coeff p (.inr q))).mul (hv q))
  have timeS (p q : I) : ContDiffOn ℝ n (fun x => time (z x) p q) Ω :=
    rawS (fun _ _ => 1) (fun _ => contDiffOn_const) p q
  let v (x : E) : Point := ![(w x).1,(w x).2,-(w x).1-(w x).2]
  have hv (a : I) : ContDiffOn ℝ n (fun x => v x a) Ω := by
    fin_cases a <;> first | exact hw.fst | exact hw.snd | exact hw.fst.neg.sub hw.snd
  exact (prod_entries (fun x => safeInv (time (z x))) (fun x => raw (z x) (v x))
    (inv_entries _ timeS (fun x hx => by linarith [ht x hx])) (rawS _ hv) i j).neg

#print axioms normalized_on

private theorem form_on (A : E → Mat) (p q : E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ n (fun x => A x i j) Ω)
    (hp : ContDiffOn ℝ n p Ω) (hq : ContDiffOn ℝ n q Ω) (v w : Point) :
    ContDiffOn ℝ n (fun x => energy (A x) (p x) (q x) v w) Ω := by
  have actS (u : Point) (i : I) : ContDiffOn ℝ n (fun x => act (A x) u i) Ω := by
    unfold act
    exact (((ha i 0).mul contDiffOn_const).add ((ha i 1).mul contDiffOn_const)).add
      ((ha i 2).mul contDiffOn_const)
  have twice (u : Point) (i : I) : ContDiffOn ℝ n (fun x => act (A x) (act (A x) u) i) Ω :=
    (((ha i 0).mul (actS u 0)).add ((ha i 1).mul (actS u 1))).add ((ha i 2).mul (actS u 2))
  have compS (i : I) : ContDiffOn ℝ n (fun x => component (A x) (p x) (q x) v w i) Ω := by
    unfold component pairing
    repeat' first | exact hp | exact hq | exact twice _ _ | exact actS _ _ | exact contDiffOn_const |
      apply ContDiffOn.add | apply ContDiffOn.sub | apply ContDiffOn.neg | apply ContDiffOn.mul
  exact ((compS 0).add (compS 1)).add (compS 2)

/-- Regularity of the actual energy, including mixed direction and base
derivatives when both are among the parameters of M. -/
theorem symmetrizer_on (M : E → Mat)
    (h : ∀ i j, ContDiffOn ℝ n (fun x => M x i j) Ω) (v w : Point) :
    ContDiffOn ℝ n (fun x => energy (centered (M x)) (pc (M x)) (qc (M x)) v w) Ω := by
  let B (x : E) := centered (M x)
  have tr : ContDiffOn ℝ n (fun x => meanTrace (M x)) Ω :=
    (((h 0 0).add (h 1 1)).add (h 2 2)).div_const 3
  have hb (i j : I) : ContDiffOn ℝ n (fun x => B x i j) Ω := by
    unfold B centered shift; split <;> first | exact (h i j).sub tr | exact h i j
  have p : ContDiffOn ℝ n (fun x => pc (M x)) Ω := by
    change ContDiffOn ℝ n (fun x => quadCoeff (B x)) Ω
    unfold quadCoeff
    exact (((((((hb 0 0).pow 2).add ((hb 1 1).pow 2)).add ((hb 2 2).pow 2)).div_const 2).add
      ((hb 0 1).mul (hb 1 0))).add ((hb 0 2).mul (hb 2 0))).add ((hb 1 2).mul (hb 2 1))
  have q := PivotRegularity.determinant_on B hb
  exact form_on B (fun x => quadCoeff (B x)) (fun x => (B x).det) hb p q v w

#print axioms symmetrizer_on

def symbol (z : Jet) (w : Transverse) (v₁ v₂ : Point) : ℝ :=
  let M := normalized z w
  energy (centered M) (pc M) (qc M) v₁ v₂

/-- One bound for the specified order over the whole compact parameter
set, which may include both spatial positions and transverse directions.
The bound may depend on the given family and on the order. -/
theorem compact_derivative_bound (k : ℕ) (z : E → Jet) (w : E → Transverse)
    (h₀ : ContDiffOn ℝ k (fun x => (z x).1) Ω)
    (h₁ : ∀ (a : Fin 2) (p q : I), ContDiffOn ℝ k (fun x => (z x).2.1 a p q) Ω)
    (h₂ : ∀ (a : Fin 2) (p q r : I), ContDiffOn ℝ k (fun x => (z x).2.2 a p q r) Ω)
    (hw : ContDiffOn ℝ k w Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot (z x)).det) (ht : ∀ x ∈ Ω, 4 < (time (z x)).det)
    (v₁ v₂ : Point) (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K) (sub : K ⊆ Ω) :
    ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ k
      (fun y => symbol (z y) (w y) v₁ v₂) Ω x‖ ≤ C := by
  have en : ContDiffOn ℝ k (fun y => symbol (z y) (w y) v₁ v₂) Ω :=
    symmetrizer_on (fun x => normalized (z x) (w x)) (normalized_on z w h₀ h₁ h₂ hw hp ht) v₁ v₂
  exact hK.exists_bound_of_continuousOn ((en.continuousOn_iteratedFDerivWithin
    (m:=k) le_rfl hΩ.uniqueDiffOn).mono sub)

#print axioms compact_derivative_bound
end
end Schlafli.ThreeSmoothChart
