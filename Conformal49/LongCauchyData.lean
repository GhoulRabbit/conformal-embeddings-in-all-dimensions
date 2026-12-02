import Conformal49.LongGram

/-! Velocity data for the induction of Long, Theorem 3.1. The normal
derivatives are input as linear maps, not as an already existing velocity.
The affine Gram correction and the positive square root construct that
velocity on a neighborhood and recover its prescribed derivatives. -/
namespace Conformal49.LongCauchyData
noncomputable section
open Filter Set LongGram
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

def contract (A : Frame m n) (W : Fin m → E →L[ℝ] ℝ) (j : Fin n) : E →L[ℝ] ℝ :=
  ∑ i, A i j • W i

private theorem projected_derivative (A : E → Frame m n) (b : E → Vec n)
    (W : Fin m → E →L[ℝ] ℝ) (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) 0)
    (db : ∀ j, HasFDerivAt (fun y => b y j) (contract (A 0) W j) 0) (j : Fin n) :
    HasFDerivAt (fun y => LongGram.residual (A y) (fun i => W i y) (b y) j) (0 : E →L[ℝ] ℝ) 0 := by
  have term (i : Fin m) : HasFDerivAt (fun y => A y i j * W i y)
      (A 0 i j • W i) 0 := by
    simpa using ((hA i j).differentiableAt.hasFDerivAt.mul (W i).hasFDerivAt)
  have sum := HasFDerivAt.sum (u:=Finset.univ) (fun i _ => term i)
  simpa [LongGram.residual, Matrix.mulVec, dotProduct, contract] using (db j).sub sum

theorem velocity (A : E → Frame m n) (b : E → Vec n) (gtt : E → ℝ)
    (W : Fin m → E →L[ℝ] ℝ) (hA : ∀ i j, AnalyticAt ℝ (fun y => A y i j) 0)
    (rank : Function.Injective (A 0).mulVec) (hb : AnalyticAt ℝ b 0) (b0 : b 0 = 0)
    (db : ∀ j, HasFDerivAt (fun y => b y j) (contract (A 0) W j) 0)
    (ht : AnalyticAt ℝ gtt 0) (ht0 : gtt 0 = 1) (dt : HasFDerivAt gtt (0 : E →L[ℝ] ℝ) 0) :
    ∃ (U : Set E) (v : E → Vec m) (r : E → ℝ), IsOpen U ∧ (0 : E) ∈ U ∧
      AnalyticOnNhd ℝ v U ∧ AnalyticOnNhd ℝ r U ∧ v 0 = 0 ∧ r 0 = 1 ∧
      (∀ i, HasFDerivAt (fun y => v y i) (W i) 0) ∧ HasFDerivAt r (0 : E →L[ℝ] ℝ) 0 ∧
      ∀ y ∈ U, (A y).transpose.mulVec (v y) = b y ∧ 0 < r y ∧
        (∑ i, (v y i)^2) + (r y)^2 = gtt y := by
  let w : E → Vec m := fun y i => W i y
  have w0 : w 0 = 0 := funext fun i => (W i).map_zero
  have wa : AnalyticAt ℝ w 0 := analyticAt_pi_iff.mpr fun i => (W i).analyticAt 0
  let v := fun y => project (A y) (w y) (b y)
  have hd := regular (A 0) rank
  have va := project_analytic A w b hA wa hb hd
  have match0 : (A 0).transpose.mulVec (w 0) = b 0 := by rw [b0,w0,Matrix.mulVec_zero]
  have v0 : v 0 = 0 := (fixes _ _ _ match0).trans w0
  have dv (i : Fin m) : HasFDerivAt (fun y => v y i) (W i) 0 :=
    project_first_jet A w b hA hd match0 (projected_derivative A b W hA db) i (W i) (W i).hasFDerivAt
  let q := fun y => gtt y - ∑ i, (v y i)^2
  have qa : AnalyticAt ℝ q 0 := ht.sub (Finset.analyticAt_sum Finset.univ
    (fun i _ => ((analyticAt_pi_iff.mp va) i).pow 2))
  have q0 : q 0 = 1 := by simp [q,v0,ht0]
  have dq : HasFDerivAt q (0 : E →L[ℝ] ℝ) 0 := by
    have term (i : Fin m) : HasFDerivAt (fun y => (v y i)^2) (0 : E →L[ℝ] ℝ) 0 := by
      simpa [sq,v0] using (dv i).mul (dv i)
    simpa [q] using dt.sub (HasFDerivAt.sum (u:=Finset.univ) (fun i _ => term i))
  let r := fun y => Real.sqrt (q y)
  have qp : 0 < q 0 := q0 ▸ zero_lt_one
  have ra : AnalyticAt ℝ r 0 := (Real.contDiffAt_sqrt qp.ne').analyticAt.comp qa
  have dr : HasFDerivAt r (0 : E →L[ℝ] ℝ) 0 := by simpa [r] using dq.sqrt qp.ne'
  have gramEntries (i j : Fin n) : AnalyticAt ℝ (fun y => gram (A y) i j) 0 :=
    Finset.analyticAt_sum Finset.univ (fun k _ => (hA k i).mul (hA k j))
  have detA : AnalyticAt ℝ (fun y => (gram (A y)).det) 0 := by
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_sum _ (fun s _ => analyticAt_const.mul
      (Finset.analyticAt_prod _ (fun i _ => gramEntries (s i) i)))
  have nearby : ∀ᶠ y in 𝓝 (0 : E), AnalyticAt ℝ v y ∧ AnalyticAt ℝ r y ∧
      (gram (A y)).det ≠ 0 ∧ 0 < q y := by
    filter_upwards [va.eventually_analyticAt, ra.eventually_analyticAt,
      detA.continuousAt.eventually_ne hd, qa.continuousAt.eventually (lt_mem_nhds qp)]
      with y hv hr hd' hp using ⟨hv,hr,hd',hp⟩
  obtain ⟨U,hU,hop,hz⟩ := mem_nhds_iff.mp nearby
  refine ⟨U,v,r,hop,hz,fun y hy => (hU hy).1,fun y hy => (hU hy).2.1,
    v0,by simp [r,q0],dv,dr,?_⟩
  intro y hy
  obtain ⟨_,_,hdet,hpos⟩ := hU hy
  refine ⟨satisfies _ _ _ hdet, Real.sqrt_pos.mpr hpos, ?_⟩
  dsimp only [r]
  rw [Real.sq_sqrt hpos.le]
  dsimp only [q]
  ring

open Schlafli.FourDimAnalyticSlice (part part_analytic)

/-- Columns of the actual slice map's differential and selected second
derivatives, in the order used by the affine constraints. -/
def sliceFrame {d l : ℕ} (slots : Fin l → Fin d × Fin d) (f : Fin m → Vec d → ℝ)
    (y : Vec d) : Frame m (d+l) := fun i =>
  Fin.addCases (fun a => part a (f i) y)
    (fun j => part (slots j).1 (part (slots j).2 (f i)) y)

def sliceRhs {d l : ℕ} (slots : Fin l → Fin d × Fin d) (mixed : Fin d → Vec d → ℝ)
    (gamma : Fin d → Fin d → Vec d → ℝ) (y : Vec d) : Vec (d+l) :=
  Fin.addCases (fun a => mixed a y) (fun j => gamma (slots j).1 (slots j).2 y)

/-- The actual tangent and Hessian constraints, on one open neighborhood,
with the complete mixed and transverse center derivatives. Long's two
induction steps use one and two spatial variables, respectively. -/
theorem slice_velocity {d l : ℕ} (slots : Fin l → Fin d × Fin d) (f : Fin m → Vec d → ℝ)
    (mixed : Fin d → Vec d → ℝ) (gamma : Fin d → Fin d → Vec d → ℝ) (gtt : Vec d → ℝ)
    (W : Fin m → Vec d →L[ℝ] ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hm : ∀ a, AnalyticAt ℝ (mixed a) 0) (hg : ∀ a c, AnalyticAt ℝ (gamma a c) 0)
    (rank : Function.Injective (sliceFrame slots f 0).mulVec)
    (b0 : sliceRhs slots mixed gamma 0 = 0)
    (db : ∀ j, HasFDerivAt (fun y => sliceRhs slots mixed gamma y j)
      (contract (sliceFrame slots f 0) W j) 0)
    (ht : AnalyticAt ℝ gtt 0) (ht0 : gtt 0 = 1)
    (dt : HasFDerivAt gtt (0 : Vec d →L[ℝ] ℝ) 0) :
    ∃ (U : Set (Vec d)) (v : Vec d → Vec m) (r : Vec d → ℝ), IsOpen U ∧ 0 ∈ U ∧
      AnalyticOnNhd ℝ v U ∧ AnalyticOnNhd ℝ r U ∧ v 0 = 0 ∧ r 0 = 1 ∧
      (∀ i, HasFDerivAt (fun y => v y i) (W i) 0) ∧ HasFDerivAt r (0 : Vec d →L[ℝ] ℝ) 0 ∧
      ∀ y ∈ U, (∀ a, (∑ i, part a (f i) y * v y i) = mixed a y) ∧
        (∀ j, (∑ i, part (slots j).1 (part (slots j).2 (f i)) y * v y i) =
          gamma (slots j).1 (slots j).2 y) ∧
        0 < r y ∧ (∑ i, (v y i)^2) + (r y)^2 = gtt y := by
  have hA (i : Fin m) (j : Fin (d+l)) : AnalyticAt ℝ (fun y => sliceFrame slots f y i j) 0 := by
    induction j using Fin.addCases with
    | left a => simpa [sliceFrame] using part_analytic (i:=a) (hf i)
    | right j =>
      simpa [sliceFrame] using (part_analytic (i:=(slots j).1) (part_analytic (i:=(slots j).2) (hf i)))
  have hb : AnalyticAt ℝ (sliceRhs slots mixed gamma) 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    induction j using Fin.addCases with
    | left a => simpa [sliceRhs] using hm a
    | right j => simpa [sliceRhs] using hg (slots j).1 (slots j).2
  obtain ⟨U,v,r,hop,hz,va,ra,v0,r0,dv,dr,hU⟩ :=
    velocity (sliceFrame slots f) _ _ W hA rank hb b0 db ht ht0 dt
  refine ⟨U,v,r,hop,hz,va,ra,v0,r0,dv,dr,?_⟩
  intro y hy
  obtain ⟨he,hr,hs⟩ := hU y hy
  refine ⟨?_,?_,hr,hs⟩
  · intro a
    simpa [Matrix.mulVec,dotProduct,sliceFrame,sliceRhs] using congrFun he (Fin.castAdd l a)
  · intro j
    simpa [Matrix.mulVec,dotProduct,sliceFrame,sliceRhs] using congrFun he (Fin.natAdd d j)

end
end Conformal49.LongCauchyData
