import Conformal49.LongThreePullback

/-! Normalize the full three-dimensional metric before constructing its
Cauchy surface. The input has the usual Gauss equalities at the centre;
no extra Christoffel jet condition on the original coordinates is imposed. -/
namespace Conformal49.LongThreeNormalize
noncomputable section
open Filter Set Schlafli.DirectionalJetWords LongCubic LongGram LongSurfaceCK LongSurfaceEvolution
open LongThreeInitial LongThreeMetric LongThreePullback
open scoped ContDiff Topology

private def projection (i : Fin 2) : D →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ] i
private def coord (x : D) (i : Fin 2) := projection i x

private def tensorOnPlane (c : Fin 2 → Fin 2 → Fin 2 → ℝ) : Tri D :=
  ∑ i, ∑ j, ∑ k, c i j k • (projection i).smulRight ((projection j).smulRight (projection k))

private theorem tensor_value (c : Fin 2 → Fin 2 → Fin 2 → ℝ) (x y z : D) :
    tensorOnPlane c x y z = tensor c (coord x) (coord y) (coord z) := by
  simp only [tensorOnPlane,tensor,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

private theorem coord_axis (i : Fin 2) : coord (LongThreeMetric.axis i) = LongCubic.axis i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [coord,projection,LongThreeMetric.axis,LongCubic.axis,dx,dt,Pi.single_apply]

def form {m : ℕ} (B K L : Vec m) (i j : Fin 2) := (![![B,K],![K,L]] i) j
def mixed {m : ℕ} (P Q : Vec m) (a : Fin 2) := (![P,Q] a)

private theorem form_sym {m : ℕ} (B K L : Vec m) (i j : Fin 2) : form B K L i j = form B K L j i := by
  fin_cases i <;> fin_cases j <;> rfl

def mismatch {m : ℕ} (g : Ambient) (B K L P Q : Vec m) (i j k : Fin 2) :=
  dir (sp k) (g.gamma i j) 0 - form B K L i j ⬝ᵥ mixed P Q k

/-- The symmetry of this cubic coefficient array is precisely the mixed
Gauss identity in coordinates with vanishing first metric derivatives. -/
def MixedGauss {m : ℕ} (g : Ambient) (B K L P Q : Vec m) : Prop :=
  ∀ i j k, dir (sp k) (g.gamma i j) 0 - dir (sp i) (g.gamma k j) 0 =
    form B K L i j ⬝ᵥ mixed P Q k - form B K L k j ⬝ᵥ mixed P Q i

theorem adapted_chart {m : ℕ} (g : Ambient) (B K L P Q : Vec m) (h : Normalized g)
    (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (gauss : g.slice.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K) (mg : MixedGauss g B K L P Q) :
    ∃ T : Tri D, Symmetric T ∧ Adapted (pulled T g) B K L P Q := by
  let c := mismatch g B K L P Q
  have symmetry₁ (i j k) : c i j k = c j i k := by
    have gs : g.gamma i j = g.gamma j i := by
      funext y
      simp only [Ambient.gamma,LongShear.gamma,sym i j,add_comm]
    change dir (sp k) (g.gamma i j) 0 - _ = dir (sp k) (g.gamma j i) 0 - _
    rw [gs,form_sym B K L i j]
  have outer (i j k) : c i j k = c k j i := by
    dsimp only [c,mismatch]
    linarith only [mg i j k]
  have symmetry₂ (i j k) : c i j k = c i k j :=
    (symmetry₁ i j k).trans ((outer j i k).trans (symmetry₁ k i j))
  have s := symmetric_tensor c symmetry₁ symmetry₂
  let T := tensorOnPlane c
  have sT : Symmetric T := by
    constructor
    · intro x y z
      exact (tensor_value c x y z).trans ((s.first _ _ _).trans (tensor_value c y x z).symm)
    · intro x y z
      exact (tensor_value c x y z).trans ((s.last _ _ _).trans (tensor_value c x z y).symm)
  have val (i j k) : T (LongThreeMetric.axis i) (LongThreeMetric.axis j) (LongThreeMetric.axis k) = c i j k := by
    rw [show T = tensorOnPlane c from rfl,tensor_value,coord_axis,coord_axis,coord_axis,on_axes]
  refine ⟨T,sT,normalized T sT h,(slice_curvature T sT h).trans gauss,?_⟩
  intro j k
  let a := (pair j).1
  let b := (pair j).2
  have eq := LongShear.normalization T sT (LongThreeMetric.axis a) (LongThreeMetric.axis b)
    (LongThreeMetric.axis k) (h.tangentA a b) (h.mixedA a) (h.mixedA b) h.transverseA h.transverse0
  change dir (LongShear.sp (LongThreeMetric.axis k)) (LongShear.transformed T (LongThreeMetric.axis a) (LongThreeMetric.axis b)
    (g.tangent a b) (g.mixed a) (g.mixed b) g.transverse) 0 = _
  rw [eq,val]
  change dir (sp k) (g.gamma a b) 0 - (dir (sp k) (g.gamma a b) 0 - form B K L a b ⬝ᵥ mixed P Q k) = _
  rw [sub_sub_cancel]
  fin_cases j <;> rfl

/-- An unrestricted normalized analytic metric with Gauss-compatible jets
and the independent flag gives all the Cauchy data for the third dimension.
The surface itself has already been constructed from the metric. -/
theorem prepare_original {m : ℕ} (ck : FirstOrder (State (Vec (m+2)))) (g : Ambient)
    (B K L P Q : Vec m) (h : Normalized g) (sym : ∀ i j, g.tangent i j = g.tangent j i)
    (rank : Function.Injective (normals B K L).mulVec)
    (gauss : g.slice.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K) (mg : MixedGauss g B K L P Q) :
    ∃ T : Tri D, Symmetric T ∧ Adapted (pulled T g) B K L P Q ∧
      Prepared (pulled T g).slice (pulled T g).data (trace (pulled T g).transverse) B K L P Q := by
  obtain ⟨T,s,a⟩ := adapted_chart g B K L P Q h sym gauss mg
  exact ⟨T,s,a,prepared ck (pulled T g) B K L P Q rank a⟩

end
end Conformal49.LongThreeNormalize
