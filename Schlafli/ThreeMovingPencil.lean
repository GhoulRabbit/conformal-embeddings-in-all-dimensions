import Schlafli.ThreeMovingGeometry

set_option maxRecDepth 2600
namespace Schlafli.ThreeMovingPencil
open Matrix ThreePolynomialEnergy ThreeMovingGeometry
open scoped Topology
noncomputable section

abbrev I := Fin 3
abbrev Six := I ⊕ I
/-- First/second derivatives of the three horizontal and two vertical
components. The unused third vertical coordinate is ignored. -/
abbrev Jet := ℝ × (Fin 2 → Mat) × (Fin 2 → I → Mat)

def met (z : Jet) (i j : I) : ℝ :=
  (1:Mat) i j + z.1*(z.2.1 0 i j+z.2.1 0 j i+
    z.2.1 1 i 0*z.2.1 1 j 0+z.2.1 1 i 1*z.2.1 1 j 1+
    z.1*∑ k,z.2.1 0 i k*z.2.1 0 j k)
def normalRow (z : Jet) (i j k : I) : ℝ :=
  if k.val=2 then met z i j else z.2.2 1 i j k
def tangentRight (z : Jet) : Mat := fun i k => if k.val=2 then 0 else z.2.1 1 i k
def pivot (z : Jet) : Matrix Six Six ℝ :=
  fromBlocks (1+z.1 • z.2.1 0) (tangentRight z)
    (fun i k => z.1*z.2.2 0 i i k) (fun i k => normalRow z i i k)
def leftIndex : I → I := ![1,0,0]
def rightIndex : I → I := ![2,2,1]
def remaining (z : Jet) : Matrix I Six ℝ := fun i =>
  Sum.elim (fun k => z.1*z.2.2 0 (leftIndex i) (rightIndex i) k)
    (normalRow z (leftIndex i) (rightIndex i))

def seed (d : Fin 2 → Mat) (t : I → Mat) : Jet :=
  (0,d,fun b i j k => if b.val=0 then t i j k else
    if k.val=0 then (ThreeReferenceData.first i j:ℝ) else (ThreeReferenceData.second i j:ℝ))
def D : Mat := fun i j => if j.val=2 then 1 else if i.val=j.val then 2 else 0
def R : Mat := fun i j => if i.val=j.val then -1 else 1/2
def W : Matrix I Six ℝ := fun i => Sum.elim (fun _ => 0) (R i)

theorem pivot_seed (d t) : pivot (seed d t) = fromBlocks 1 (tangentRight (seed d t)) 0 D := by
  have h : (fun i k => normalRow (seed d t) i i k) = D := by
    ext i k; fin_cases i <;> fin_cases k <;> norm_num [normalRow,met,seed,D,
      ThreeReferenceData.first,ThreeReferenceData.second,ThreeReferenceData.symmetric,Matrix.one_apply,I]
  unfold pivot
  rw [h]
  have hz : (seed d t).1=0 := rfl
  simp only [hz,zero_smul,add_zero,zero_mul]; rfl

theorem pivot_det (d t) : (pivot (seed d t)).det=4 := by
  rw [pivot_seed, det_fromBlocks_zero₂₁,det_one,one_mul,det_fin_three]
  norm_num [D,I]

/-- A continuous extension of the true inverse from the positive determinant chart. -/
def safeInv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :=
  (max 1 A.det)⁻¹ • A.adjugate
theorem safe_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (h : 1 ≤ A.det) :
    safeInv A = A⁻¹ := by simp [safeInv,Matrix.inv_def,max_eq_right h,Ring.inverse_eq_inv]
private theorem safe_cont {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (safeInv (n:=n)) := by
  have h : Continuous (fun A : Matrix n n ℝ => max 1 A.det) :=
    continuous_const.max continuous_id.matrix_det
  exact (h.inv₀ (fun A => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul
    continuous_id.matrix_adjugate

theorem seed_predict (d t) : remaining (seed d t) * safeInv (pivot (seed d t)) = W := by
  have base : W * pivot (seed d t) = remaining (seed d t) := by
    rw [pivot_seed]
    ext i j
    rcases j with j|j
    · simp [Matrix.mul_apply,Fintype.sum_sum_type,W,remaining,seed]
    · fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply,Fintype.sum_sum_type,W,D,R,remaining,leftIndex,rightIndex,
          normalRow,met,seed,ThreeReferenceData.first,ThreeReferenceData.second,
          ThreeReferenceData.symmetric,Fin.sum_univ_three,Matrix.one_apply,I] <;> rfl
  have hu : IsUnit (pivot (seed d t)).det := by rw [pivot_det]; norm_num
  rw [safe_eq _ (by rw [pivot_det]; norm_num),← base,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,
    Matrix.mul_one]

def offTwice (ξ : Point) : Mat := !![0,ξ 2,ξ 1; ξ 2,0,ξ 0; ξ 1,ξ 0,0]
def raw (z : Jet) (ξ : Point) : Mat := fun i j =>
  offTwice ξ i j-2*(remaining z * safeInv (pivot z)) i (.inr j)*ξ j
def time (z : Jet) := raw z (fun _ => 1)
def normalized (z : Jet) (w : Transverse) : Mat :=
  -(safeInv (time z)*raw z ![w.1,w.2,-w.1-w.2])

theorem raw_seed (d t) (ξ : Point) : raw (seed d t) ξ = ThreeSymbol.pencil (ξ 0) (ξ 1) (ξ 2) := by
  ext i j
  simp only [raw,seed_predict,W,Sum.elim_inr]
  fin_cases i <;> fin_cases j <;> norm_num [R,offTwice,ThreeSymbol.pencil,I] <;> ring <;> rfl

private theorem time_seed (d t) : time (seed d t)=(2:ℝ) • (1:Mat) := by
  rw [time,raw_seed]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ThreeSymbol.pencil,Matrix.one_apply]

theorem time_det (d t) : (time (seed d t)).det = 8 := by
  rw [time_seed,Matrix.det_smul]; norm_num

theorem normalized_seed (d t) (w : Transverse) : normalized (seed d t) w = reference w.1 w.2 := by
  have h : safeInv (time (seed d t))=(1/2:ℝ) • (1:Mat) := by
    rw [safe_eq _ (by rw [time_det]; norm_num),time_seed]
    apply Matrix.inv_eq_left_inv
    simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [normalized,h,raw_seed,Matrix.smul_mul,Matrix.one_mul]
  ext i j; change -(1/2*(ThreeSymbol.pencil w.1 w.2 (-w.1-w.2) i j)) = -_/2; ring

private theorem cmet (i j : I) : Continuous (fun z : Jet => met z i j) := by
  unfold met; fun_prop
private theorem crow (i j k : I) : Continuous (fun z : Jet => normalRow z i j k) := by
  unfold normalRow
  split
  · exact cmet i j
  · fun_prop
private theorem cpivot : Continuous pivot := by
  apply Continuous.matrix_fromBlocks
  · fun_prop
  · apply continuous_matrix; intro i j; unfold tangentRight; split <;> fun_prop
  · apply continuous_matrix; intro i j; fun_prop
  · exact continuous_matrix fun i j => crow i i j
private theorem cleft : Continuous remaining := by
  apply continuous_matrix; intro i j; cases j with
  | inl j => unfold remaining; dsimp only [Sum.elim_inl]; fun_prop
  | inr j => exact crow _ _ _

attribute [local irreducible] safeInv pivot remaining

private theorem cInvComp {n Y : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace Y]
    (F : Y → Matrix n n ℝ) (hF : Continuous F) :
    Continuous (fun y => safeInv (F y)) :=
  Continuous.comp (g:=safeInv (n:=n)) (f:=F) (safe_cont (n:=n)) hF

private theorem craw {X : Type*} [TopologicalSpace X] {z : X → Jet} {ξ : X → Point}
    (hz : Continuous z) (hξ : Continuous ξ) : Continuous (fun x => raw (z x) (ξ x)) := by
  let A : X → Matrix I Six ℝ := fun x => remaining (z x)
  let B : X → Matrix Six Six ℝ := fun x => safeInv (pivot (z x))
  let Q : X → Matrix I Six ℝ := fun x => A x * B x
  have ha : Continuous A := cleft.comp hz
  have hb : Continuous B := cInvComp (fun x => pivot (z x)) (Continuous.comp (g:=pivot) (f:=z) cpivot hz)
  have h : Continuous Q := Continuous.matrix_mul (A:=A) (B:=B) ha hb
  apply continuous_matrix; intro i j
  have hoff : Continuous (fun x => offTwice (ξ x) i j) := by
    fin_cases i <;> fin_cases j <;> first | exact continuous_const |
      exact (continuous_apply (0:I)).comp hξ | exact (continuous_apply (1:I)).comp hξ |
      exact (continuous_apply (2:I)).comp hξ
  have e := Continuous.matrix_elem (A:=Q) h i (Sum.inr j)
  change Continuous (fun x => offTwice (ξ x) i j-2*Q x i (Sum.inr j)*ξ x j)
  exact hoff.sub (((continuous_const (y:=(2:ℝ))).mul e).mul ((continuous_apply j).comp hξ))
private theorem ctime : Continuous time := craw continuous_id continuous_const
theorem normalized_continuous : Continuous (fun a : Jet × Transverse => normalized a.1 a.2) := by
  apply Continuous.neg
  apply Continuous.matrix_mul (safe_cont.comp (ctime.comp continuous_fst))
  apply craw continuous_fst
  apply continuous_pi; intro i
  fin_cases i <;> first | exact continuous_snd.fst | exact continuous_snd.snd |
    exact continuous_snd.fst.neg.sub continuous_snd.snd

def Good (z : Jet) : Prop :=
    2 < (pivot z).det ∧ 4 < (time z).det ∧
    ∀ w ∈ directions, ∀ x : Point, (81/800:ℝ)*squareNorm x ≤
      energy (centered (normalized z w)) (pc (normalized z w)) (qc (normalized z w)) x x

theorem chart (d t) : ∀ᶠ z in 𝓝 (seed d t), Good z := by
  have hp := cpivot.matrix_det
  have ht := ctime.matrix_det
  have he := common_energy_neighborhood (seed d t)
    (fun a : Jet × Transverse => normalized a.1 a.2) normalized_continuous
    (fun w _ => normalized_seed d t w)
  filter_upwards [(isOpen_lt continuous_const hp).mem_nhds
      (show 2 < (pivot (seed d t)).det by rw [pivot_det]; norm_num),
    (isOpen_lt continuous_const ht).mem_nhds
      (show 4 < (time (seed d t)).det by rw [time_det]; norm_num), he]
    with z h1 h2 hz
  exact ⟨h1,h2,hz⟩

theorem moving_rows (z : Jet) (h : 2 < (pivot z).det) (y : Six → ℝ) (v : Point) :
  (∃! b, pivot z *ᵥ b = y ∧ remaining z *ᵥ b = v) ↔
    (remaining z * safeInv (pivot z)) *ᵥ y = v := by
  rw [safe_eq _ (by linarith)]
  exact PivotReconstruction.solve_rows _ _ (isUnit_iff_ne_zero.mpr (by linarith)) _ _

/-- The principal left-hand side is twice the residual from the last three
rows when the principal diagonal input is ξᵢXᵢ and the three tangent inputs
have no first-order terms. -/
theorem residual_symbol (z : Jet) (ξ X : Point) (i : I) :
    (raw z ξ *ᵥ X) i = (offTwice ξ *ᵥ X) i -
      2*((remaining z*safeInv (pivot z)) *ᵥ
        Sum.elim (fun _ => 0) (fun j => ξ j*X j)) i := by
  simp [Matrix.mulVec, dotProduct, raw, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring

/-- Uniformity over a whole compact region even though the tangential
gradient/Hessian and vertical gradient of the seed vary with position. -/
theorem compact_chart {J X : Type*} [TopologicalSpace J] [TopologicalSpace X]
    (j₀ : J) (K : Set X) (hK : IsCompact K) (C : J × X → Jet) (hc : Continuous C)
    (h₀ : ∀ x ∈ K, ∃ d t, C (j₀,x) = seed d t) :
    ∀ᶠ j in 𝓝 j₀, ∀ x ∈ K,
      2 < (pivot (C (j,x))).det ∧ 4 < (time (C (j,x))).det ∧
      ∀ w ∈ directions, ∀ v : Point, (81/800:ℝ)*squareNorm v ≤
        energy (centered (normalized (C (j,x)) w))
          (pc (normalized (C (j,x)) w)) (qc (normalized (C (j,x)) w)) v v := by
  change ∀ᶠ j in 𝓝 j₀, ∀ x ∈ K, Good (C (j,x))
  apply hK.eventually_forall_of_forall_eventually (P:=fun j x => Good (C (j,x)))
  intro x hx
  obtain ⟨d,t,he⟩ := h₀ x hx
  have h := chart d t
  rw [← he] at h
  change ∀ᶠ a in 𝓝 (j₀,x), Good (C a)
  exact Filter.Tendsto.eventually (f:=C) (p:=Good) (hc.continuousAt (x:=(j₀,x))) h

#print axioms chart
#print axioms moving_rows
#print axioms residual_symbol
#print axioms compact_chart
end
end Schlafli.ThreeMovingPencil
