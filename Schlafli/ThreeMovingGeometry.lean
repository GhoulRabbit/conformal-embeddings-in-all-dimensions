import Schlafli.ThreePerturbationEnergy
import Schlafli.ThreeCoefficientStep
import Schlafli.PivotReconstruction
import Schlafli.MetricVariation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

namespace Schlafli.ThreeMovingGeometry
noncomputable section
open ThreePolynomialEnergy ThreeSymbol
open scoped Topology InnerProductSpace
abbrev Transverse := ℝ × ℝ

def directions : Set Transverse := {w | lengthSq w.1 w.2 = 1}

theorem directions_compact : IsCompact directions := by
  have hc : Continuous (fun w : Transverse => lengthSq w.1 w.2) := by unfold lengthSq; fun_prop
  have k := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  apply k.of_isClosed_subset (isClosed_eq hc continuous_const)
  rintro ⟨u,v⟩ h
  change u^2+v^2+(-u-v)^2=1 at h
  change (-1 ≤ u ∧ u ≤ 1) ∧ (-1 ≤ v ∧ v ≤ 1)
  have hu : u^2 ≤ 1^2 := by nlinarith [sq_nonneg v, sq_nonneg (-u-v)]
  have hv : v^2 ≤ 1^2 := by nlinarith [sq_nonneg u, sq_nonneg (-u-v)]
  exact ⟨abs_le_of_sq_le_sq' hu (by norm_num), abs_le_of_sq_le_sq' hv (by norm_num)⟩

def centered (M : Mat) : Mat := shift M (meanTrace M)
def pc (M : Mat) := quadCoeff (centered M)
def qc (M : Mat) := (centered M).det

private def valRef (u v : ℝ) (i j : Fin 3) : ℝ :=
  -(match i.val, j.val with
    | 0,0 => 2*u | 0,1 => (-u-v)-v | 0,_ => v-(-u-v)
    | 1,0 => (-u-v)-u | 1,1 => 2*v | 1,_ => u-(-u-v)
    | _,0 => v-u | _,1 => u-v | _,_ => 2*(-u-v))/2
private theorem rv (u v : ℝ) (i j : Fin 3) : reference u v i j = valRef u v i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem ref_trace (u v : ℝ) : meanTrace (reference u v) = 0 := by
  norm_num [meanTrace, rv, valRef]; ring

private theorem ref_center (u v : ℝ) : centered (reference u v) = reference u v := by
  ext i j
  simp [centered,shift,ref_trace]

theorem reference_coeffs (u v : ℝ) :
    pc (reference u v)=refP u v ∧ qc (reference u v)=refQ u v := by
  simp only [pc,qc,ref_center,Matrix.det_fin_three]
  constructor <;> norm_num [quadCoeff,rv,valRef,refP,refQ,lengthSq,product] <;> ring

private theorem continuous_center : Continuous centered := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  unfold centered shift meanTrace
  split <;> fun_prop

private theorem continuous_pc : Continuous pc := by
  exact (show Continuous quadCoeff by unfold quadCoeff; fun_prop).comp continuous_center

private theorem continuous_qc : Continuous qc := continuous_center.matrix_det

/-- A single neighborhood works for all transverse unit frequencies and all
test vectors. M can be any continuously varying normalized system. -/
theorem common_energy_neighborhood {J : Type*} [TopologicalSpace J] (j₀ : J)
    (M : J × Transverse → Mat) (hm : Continuous M)
    (base : ∀ w ∈ directions, M (j₀,w) = reference w.1 w.2) :
    ∀ᶠ j in 𝓝 j₀, ∀ w ∈ directions, ∀ x : Point,
      (81/800:ℝ)*squareNorm x ≤
        energy (centered (M (j,w))) (pc (M (j,w))) (qc (M (j,w))) x x := by
  have hp := continuous_pc.comp hm
  have hq := (continuous_qc.comp hm).pow 2
  apply directions_compact.eventually_forall_of_forall_eventually
  intro w hw
  obtain ⟨e1,e2⟩ := reference_coeffs w.1 w.2
  have he : lengthSq w.1 w.2 = 1 := hw
  have pv : pc (M (j₀,w)) = 7/8 := by rw [base w hw,e1,refP,he]; ring
  have qv : (qc (M (j₀,w)))^2 < 1/25 := by
    rw [base w hw,e2,refQ]
    have bound := product_bound w.1 w.2
    rw [he] at bound
    nlinarith only [bound]
  have hset : IsOpen {z : J × Transverse | 3/4 < pc (M z) ∧ pc (M z) < 1 ∧ (qc (M z))^2 < 1/25} :=
    (isOpen_lt continuous_const hp).inter ((isOpen_lt hp continuous_const).inter (isOpen_lt hq continuous_const))
  have here : (3/4 : ℝ)<pc (M (j₀,w)) ∧ pc (M (j₀,w))<1 ∧ (qc (M (j₀,w)))^2<1/25 := by
    rw [pv]; exact ⟨by norm_num, by norm_num, qv⟩
  filter_upwards [hset.mem_nhds here] with z hz
  exact fun x => perturbed_lower _ _ _ hz.1.le hz.2.1.le hz.2.2.le x

#print axioms common_energy_neighborhood

open ThreeReferenceData in
/-- The three tangent rows of the regularized s=0 system may depend on x through
the two normal gradients. They impose no extra compatibility conditions.
The three diagonal Hessian rows determine unique scalar and normal components. -/
theorem zero_rows (g₁ g₂ X : Idx → ℝ) (S : Form) (hs : ∀ i j, S i j = S j i) :
    (∃ (U : Idx → ℝ) (v₁ v₂ b : ℝ),
      (∀ i, U i + g₁ i*v₁ + g₂ i*v₂ = X i) ∧
      ∀ i j, (first i j : ℝ)*v₁ + (second i j : ℝ)*v₂ + (delta i j : ℝ)*b = S i j) ↔
    (∀ i, ThreeCoefficientStep.checkRows S i = 0) := by
  constructor
  · rintro ⟨U,v₁,v₂,b,hU,hv⟩ i
    fin_cases i <;> simp only [ThreeCoefficientStep.checkRows] <;>
      simp only [← hv] <;> norm_num [first,second,delta,ThreeReferenceData.symmetric] <;> ring
  · intro hz
    refine ⟨fun i => X i-g₁ i*((S 0 0-S 2 2)/2)-g₂ i*((S 1 1-S 2 2)/2),
      (S 0 0-S 2 2)/2,(S 1 1-S 2 2)/2,S 2 2,fun i => by ring,?_⟩
    intro i j
    have h := HomogeneousLift.reconstruct S hs (hz 0) (hz 1) (hz 2) i j
    linear_combination -h

#print axioms zero_rows
end
end Schlafli.ThreeMovingGeometry
