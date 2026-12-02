import Schlafli.PeriodicGeometricExtension
import Schlafli.ThreeSmoothChart

namespace Schlafli.GeometricInputRegularity
open Set Matrix ThreeMovingPencil ThreePolynomialEnergy ThreeMovingGeometry MovingEvolution MovingMetricIdentity
open ParameterVariation RealCauchyRightInverse CauchyToMetric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 550
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {n : WithTop ℕ∞}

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

theorem coefficient_factors (z : E → Jet)
    (h₀ : ContDiffOn ℝ n (fun x => (z x).1) Ω)
    (h₁ : ∀ (a : Fin 2) (p q : I), ContDiffOn ℝ n (fun x => (z x).2.1 a p q) Ω)
    (h₂ : ∀ (a : Fin 2) (p q k : I), ContDiffOn ℝ n (fun x => (z x).2.2 a p q k) Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot (z x)).det) (ht : ∀ x ∈ Ω, 4 < (ThreeMovingPencil.time (z x)).det) :
    (∀ i j, ContDiffOn ℝ n (fun x => mix (z x) i j) Ω) ∧
    (∀ i j, ContDiffOn ℝ n (fun x => safeInv (ThreeMovingPencil.time (z x)) i j) Ω) := by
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
  exact ⟨coeff,inv_entries _ timeS (fun x hx => by linarith [ht x hx])⟩

/-- Joint smoothness of the lower-order coefficient for an arbitrary raw jet
on the positive chart, before specializing to any physical input. -/
theorem zeroth_on (z : E → Jet)
    (h₀ : ContDiffOn ℝ n (fun x => (z x).1) Ω)
    (h₁ : ∀ (a : Fin 2) (p q : I), ContDiffOn ℝ n (fun x => (z x).2.1 a p q) Ω)
    (h₂ : ∀ (a : Fin 2) (p q k : I), ContDiffOn ℝ n (fun x => (z x).2.2 a p q k) Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot (z x)).det) (ht : ∀ x ∈ Ω, 4 < (ThreeMovingPencil.time (z x)).det) :
    ∀ i j, ContDiffOn ℝ n (fun x => zeroth (z x) i j) Ω := by
  obtain ⟨mixS,invS⟩ := coefficient_factors z h₀ h₁ h₂ hp ht
  intro i j
  change ContDiffOn ℝ n (fun x => ∑ k, safeInv (ThreeMovingPencil.time (z x)) i k * (2*mix (z x) k (.inl j))) Ω
  exact ContDiffOn.sum (fun k _ => (invS i k).mul (contDiffOn_const.mul (mixS k (.inl j))))

#print axioms zeroth_on

theorem source_on (z : E → Jet)
    (h₀ : ContDiffOn ℝ n (fun x => (z x).1) Ω)
    (h₁ : ∀ (a : Fin 2) (p q : I), ContDiffOn ℝ n (fun x => (z x).2.1 a p q) Ω)
    (h₂ : ∀ (a : Fin 2) (p q k : I), ContDiffOn ℝ n (fun x => (z x).2.2 a p q k) Ω)
    (hp : ∀ x ∈ Ω, 2 < (pivot (z x)).det) (ht : ∀ x ∈ Ω, 4 < (ThreeMovingPencil.time (z x)).det)
    (H : E → J3) (hH : ∀ i j, ContDiffOn ℝ n (fun x => H x i j) Ω) :
    ∀ i, ContDiffOn ℝ n (fun x => RealCauchyRightInverse.source (z x) (H x) i) Ω := by
  obtain ⟨mixS,invS⟩ := coefficient_factors z h₀ h₁ h₂ hp ht
  have stackS (i : Six) : ContDiffOn ℝ n (fun x => stack 0 (-diag3 (H x)) i) Ω := by
    rcases i with i|i; exact contDiffOn_const; exact (hH i i).neg
  have forceS (i) : ContDiffOn ℝ n (fun x => MovingEvolution.force (z x) 0 (H x) i) Ω := by
    change ContDiffOn ℝ n (fun x => (2:ℝ)*(H x (leftIndex i) (rightIndex i) + ∑ j, mix (z x) i j * stack 0 (-diag3 (H x)) j)) Ω
    exact contDiffOn_const.mul ((hH (leftIndex i) (rightIndex i)).add (ContDiffOn.sum (fun j _ => (mixS i j).mul (stackS j))))
  intro i
  change ContDiffOn ℝ n (fun x => ∑ k, safeInv (ThreeMovingPencil.time (z x)) i k * MovingEvolution.force (z x) 0 (H x) k) Ω
  exact ContDiffOn.sum (fun k _ => (invS i k).mul (forceS k))

#print axioms source_on

attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time ThreeMovingPencil.safeInv ThreeMovingPencil.normalized MovingEvolution.mix

/-- Smoothness of all entries of the actual reduced evolution and of its actual
forcing follows from smooth geometric inputs and the three original signs. -/
theorem regular {s R : ℝ} (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
    (hu : ContDiffOn ℝ ∞ u (Metric.ball 0 R)) (hv : ContDiffOn ℝ ∞ v (Metric.ball 0 R))
    (hw : ContDiffOn ℝ ∞ w (Metric.ball 0 R)) (he : ∀ i j, ContDiffOn ℝ ∞ (fun x => e x i j) (Metric.ball 0 R))
    (pos : ∀ x∈Metric.ball 0 R, 0<1+s*w x)
    (hp : ∀ x∈Metric.ball 0 R, 2<(pivot (actualJet s u v x)).det)
    (ht : ∀ x∈Metric.ball 0 R, 4<(ThreeMovingPencil.time (actualJet s u v x)).det) :
    PeriodicGeometricExtension.Regular s R u v w e := by
  let O : Set T := Metric.ball 0 R
  let z := actualJet s u v
  have op : IsOpen O := Metric.isOpen_ball
  have sd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : T→Y} (hF : ContDiffOn ℝ ∞ F O) (i : I) :
      ContDiffOn ℝ ∞ (d F i) O := (hF.fderiv_of_isOpen op (m:=∞) (by simp)).clm_apply contDiffOn_const
  have ent {m : ℕ} {F : T→Fin m→ℝ} (hF : ContDiffOn ℝ ∞ F O) (i : Fin m) :
      ContDiffOn ℝ ∞ (fun x => F x i) O := (contDiff_apply ℝ ℝ i).comp_contDiffOn hF
  have h₀ : ContDiffOn ℝ ∞ (fun x => (z x).1) O := contDiffOn_const
  have h₁ (a : Fin 2) (p q : I) : ContDiffOn ℝ ∞ (fun x => (z x).2.1 a p q) O := by
    fin_cases a
    · change ContDiffOn ℝ ∞ (fun x => d u p x q) O
      exact ent (F:=d u p) (sd (F:=u) hu p) q
    · fin_cases q
      · change ContDiffOn ℝ ∞ (fun x => d v p x 0) O
        exact ent (F:=d v p) (sd (F:=v) hv p) 0
      · change ContDiffOn ℝ ∞ (fun x => d v p x 1) O
        exact ent (F:=d v p) (sd (F:=v) hv p) 1
      · exact contDiffOn_const
  have h₂ (a : Fin 2) (p q k : I) : ContDiffOn ℝ ∞ (fun x => (z x).2.2 a p q k) O := by
    fin_cases a
    · change ContDiffOn ℝ ∞ (fun x => d (d u q) p x k) O
      exact ent (F:=d (d u q) p) (sd (F:=d u q) (sd (F:=u) hu q) p) k
    · have sdv := sd (F:=d v q) (sd (F:=v) hv q) p
      fin_cases k
      · exact ent (F:=d (d v q) p) sdv 0
      · exact ent (F:=d (d v q) p) sdv 1
      · exact ent (F:=d (d v q) p) sdv 1
  have hpz : ∀ x ∈ O, 2<(pivot (z x)).det := by dsimp only [O,z]; exact hp
  have htz : ∀ x ∈ O, 4<(ThreeMovingPencil.time (z x)).det := by dsimp only [O,z]; exact ht
  obtain ⟨mixS,invS⟩ := coefficient_factors (E:=T) (Ω:=O) (n:=∞) z h₀ h₁ h₂ hpz htz
  have hH (i j) : ContDiffOn ℝ ∞ (fun x => PhysicalRightInverse.datum s w e x i j) O :=
    (he i j).div (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul hw)))
      (fun x hx => mul_ne_zero (by norm_num) (ne_of_gt (pos x hx)))
  let H := PhysicalRightInverse.datum s w e
  have stackS (i : Six) : ContDiffOn ℝ ∞ (fun x => stack 0 (-diag3 (H x)) i) O := by
    rcases i with i|i; exact contDiffOn_const; exact (hH i i).neg
  have forceS (i) : ContDiffOn ℝ ∞ (fun x => MovingEvolution.force (z x) 0 (H x) i) O := by
    change ContDiffOn ℝ ∞ (fun x => (2:ℝ)*(H x (leftIndex i) (rightIndex i) + ∑ j, mix (z x) i j * stack 0 (-diag3 (H x)) j)) O
    exact contDiffOn_const.mul ((hH (leftIndex i) (rightIndex i)).add (ContDiffOn.sum (fun j _ => (mixS i j).mul (stackS j))))
  refine ⟨?_,?_,?_⟩
  · intro d i j
    have sm (v : Transverse) := ThreeSmoothChart.normalized_on z (fun _ => v) h₀ h₁ h₂ contDiffOn_const hpz htz i j
    unfold PeriodicGeometricExtension.principal
    by_cases hd : d=0 <;> simp only [hd,if_true,if_false] <;> exact sm _
  · intro i j
    change ContDiffOn ℝ ∞ (fun x => ∑ k, safeInv (ThreeMovingPencil.time (z x)) i k * (2*mix (z x) k (.inl j))) O
    exact ContDiffOn.sum (fun k _ => (invS i k).mul (contDiffOn_const.mul (mixS k (.inl j))))
  · intro i
    change ContDiffOn ℝ ∞ (fun x => ∑ k, safeInv (ThreeMovingPencil.time (z x)) i k * MovingEvolution.force (z x) 0 (H x) k) O
    exact ContDiffOn.sum (fun k _ => (invS i k).mul (forceS k))
#print axioms regular
end
end Schlafli.GeometricInputRegularity