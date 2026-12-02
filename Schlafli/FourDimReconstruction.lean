import Schlafli.PivotRegularity
import Schlafli.PivotReconstruction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The fixed ten-row chart for the actual differential of the conformal metric map. -/
namespace Schlafli.FourDimReconstruction

open Matrix Filter
open scoped InnerProductSpace Topology
noncomputable section

abbrev E := Fin 4 → ℝ
abbrev W := EuclideanSpace ℝ (Fin 9)
abbrev ord : WithTop ℕ∞ := (⊤ : ℕ∞)

def axis (i : Fin 4) : E := Pi.single i 1

def directional {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : E → Z) (i : Fin 4) (x : E) : Z := fderiv ℝ F x (axis i)

private theorem smooth_partial {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Set E} (op : IsOpen Ω) {F : E → Z} (hf : ContDiffOn ℝ ord F Ω) (i : Fin 4) :
    ContDiffOn ℝ ord (directional F i) Ω :=
  (hf.fderiv_of_isOpen op (m := ord) (by simp [ord])).clm_apply contDiffOn_const

theorem mixed {Ω : Set E} (op : IsOpen Ω) {F : E → W}
    (hf : ContDiffOn ℝ ord F Ω) {x : E} (hx : x ∈ Ω) (i j : Fin 4) :
    directional (directional F i) j x = directional (directional F j) i x := by
  have h := hf.contDiffAt (op.mem_nhds hx)
  have dh := (hf.fderiv_of_isOpen op (m := ord) (by simp [ord])).contDiffAt (op.mem_nhds hx)
  have dd := dh.differentiableAt (by simp [ord])
  have sym := h.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  change (fderiv ℝ (fun y => fderiv ℝ F y (axis i)) x) (axis j) =
    (fderiv ℝ (fun y => fderiv ℝ F y (axis j)) x) (axis i)
  rw [fderiv_clm_apply dd (differentiableAt_const (axis i)),
      fderiv_clm_apply dd (differentiableAt_const (axis j))]
  simpa using sym.eq (axis j) (axis i)

def row (A : W) (t : ℝ) : Fin 10 → ℝ := Fin.lastCases t (fun k => A k)
def velocity (u : Fin 10 → ℝ) : W := (EuclideanSpace.equiv (Fin 9) ℝ).symm (fun k => u k.castSucc)

theorem row_action (A : W) (t : ℝ) (u : Fin 10 → ℝ) :
    row A t ⬝ᵥ u = ⟪A, velocity u⟫_ℝ + t * u (Fin.last 9) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm ((WithLp.equiv 2 _) (velocity u)) _]
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp only [row, Fin.lastCases_castSucc, Fin.lastCases_last]
  rfl

def sliceI : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def sliceJ : Fin 6 → Fin 4 := ![0,1,2,1,2,2]

def secondRow (F : E → W) (x : E) (i j : Fin 4) : Fin 10 → ℝ :=
  row (directional (directional F i) j x) ⟪directional F i x, directional F j x⟫_ℝ

def pivot (F : E → W) (x : E) : Matrix (Fin 10) (Fin 10) ℝ :=
  Fin.append (fun i => row (directional F i x) 0) (fun k => secondRow F x (sliceI k) (sliceJ k))

def remaining (F : E → W) (x : E) : Matrix (Fin 4) (Fin 10) ℝ :=
  fun i => secondRow F x i 3

abbrev Tensor := E → Matrix (Fin 4) (Fin 4) ℝ

def secondSource (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (x : E) (i j : Fin 4) :=
  (directional (X i) j x + directional (X j) i x)/2 - H x i j/(2*a x)

def pivotSource (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (x : E) : Fin 10 → ℝ :=
  Fin.append (fun i => X i x) (fun k => secondSource X a H x (sliceI k) (sliceJ k))

def restSource (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (x : E) : Fin 4 → ℝ :=
  fun i => secondSource X a H x i 3

private theorem row_smooth {Ω : Set E} {A : E → W} {t : E → ℝ}
    (hA : ContDiffOn ℝ ord A Ω) (ht : ContDiffOn ℝ ord t Ω) (k : Fin 10) :
    ContDiffOn ℝ ord (fun x => row (A x) (t x) k) Ω := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa only [row, Fin.lastCases_last] using ht
  · simpa [row] using (contDiffOn_euclidean.mp hA j)

private theorem pivot_smooth {Ω : Set E} (op : IsOpen Ω) {F : E → W} (hf : ContDiffOn ℝ ord F Ω)
    (i k : Fin 10) : ContDiffOn ℝ ord (fun x => pivot F x i k) Ω := by
  refine Fin.addCases (m := 4) (n := 6) (fun j => ?_) (fun j => ?_) i
  · simpa [pivot] using row_smooth (smooth_partial op hf j) contDiffOn_const k
  · simpa [pivot, secondRow] using row_smooth
      (smooth_partial op (smooth_partial op hf (sliceI j)) (sliceJ j))
      ((smooth_partial op hf (sliceI j)).inner ℝ (smooth_partial op hf (sliceJ j))) k

/-- The determinant defining the ten-row reconstruction chart is smooth on the entire
background domain, including where the chart may fail. -/
theorem pivot_det_smooth {Ω : Set E} (op : IsOpen Ω) {F : E → W} (hf : ContDiffOn ℝ ord F Ω) :
    ContDiffOn ℝ ord (fun x => (pivot F x).det) Ω :=
  PivotRegularity.determinant_on _ (pivot_smooth op hf)

private theorem source_smooth {Ω : Set E} (op : IsOpen Ω) {X : Fin 4 → E → ℝ}
    {a : E → ℝ} {H : Tensor} (hX : ∀ i, ContDiffOn ℝ ord (X i) Ω)
    (ha : ContDiffOn ℝ ord a Ω) (ap : ∀ x ∈ Ω, a x ≠ 0)
    (hH : ∀ i j, ContDiffOn ℝ ord (fun x => H x i j) Ω) (k : Fin 10) :
    ContDiffOn ℝ ord (fun x => pivotSource X a H x k) Ω := by
  refine Fin.addCases (m := 4) (n := 6) (fun i => ?_) (fun j => ?_) k
  · simpa [pivotSource] using hX i
  · simp only [pivotSource, Fin.append_right, secondSource]
    apply ContDiffOn.sub
    · exact ((smooth_partial op (hX _) _).add (smooth_partial op (hX _) _)).div
        contDiffOn_const (fun _ _ => by norm_num)
    · exact (hH _ _).div (contDiffOn_const.mul ha) (fun x hx => mul_ne_zero (by norm_num) (ap x hx))

/-- The first-order compatibility equation for the auxiliary four scalar fields. -/
def compatible (F : E → W) (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, (remaining F x * (pivot F x)⁻¹) *ᵥ pivotSource X a H x = restSource X a H x

/-- Solve the ten pivot rows at each point. The last entry is minus one half
of the relative variation of the conformal factor. -/
def packedVelocity (F : E → W) (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (x : E) : Fin 10 → ℝ :=
  (pivot F x)⁻¹ *ᵥ pivotSource X a H x

def fieldVelocity (F : E → W) (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (x : E) : W :=
  velocity (packedVelocity F X a H x)

def scaleVelocity (F : E → W) (X : Fin 4 → E → ℝ) (a : E → ℝ) (H : Tensor) (x : E) : ℝ :=
  -2*a x*packedVelocity F X a H x (Fin.last 9)

/-- The explicit velocities are smooth and give precisely the requested differential. -/
theorem reconstruct_explicit {Ω : Set E} (op : IsOpen Ω) {F : E → W} {X : Fin 4 → E → ℝ}
    {a : E → ℝ} {H : Tensor} (hf : ContDiffOn ℝ ord F Ω)
    (hX : ∀ i, ContDiffOn ℝ ord (X i) Ω) (ha : ContDiffOn ℝ ord a Ω)
    (ap : ∀ x ∈ Ω, a x ≠ 0) (hH : ∀ i j, ContDiffOn ℝ ord (fun x => H x i j) Ω)
    (hinv : ∀ x ∈ Ω, (pivot F x).det ≠ 0) (hc : compatible F X a H Ω) :
    ContDiffOn ℝ ord (fieldVelocity F X a H) Ω ∧ ContDiffOn ℝ ord (scaleVelocity F X a H) Ω ∧
      (∀ x ∈ Ω, ∀ i, ⟪directional F i x, fieldVelocity F X a H x⟫_ℝ = X i x) ∧
      ∀ x ∈ Ω, ∀ i j : Fin 4, i ≤ j →
        scaleVelocity F X a H x * ⟪directional F i x, directional F j x⟫_ℝ +
        a x * (⟪directional F i x, directional (fieldVelocity F X a H) j x⟫_ℝ + ⟪directional F j x, directional (fieldVelocity F X a H) i x⟫_ℝ) =
          H x i j := by
  let u (x : E) := (pivot F x)⁻¹ *ᵥ pivotSource X a H x
  let V (x : E) := velocity (u x)
  let β (x : E) := u x (Fin.last 9)
  have smooth_u (j : Fin 10) : ContDiffOn ℝ ord (fun x => u x j) Ω := by
    change ContDiffOn ℝ ord (fun x => ∑ k, (pivot F x)⁻¹ j k * pivotSource X a H x k) Ω
    apply ContDiffOn.sum
    intro k _
    exact (PivotRegularity.inverse_entry_on _ (pivot_smooth op hf) hinv j k).mul
      (source_smooth op hX ha ap hH k)
  have smooth_V : ContDiffOn ℝ ord V Ω :=
    contDiffOn_euclidean.mpr (fun k => smooth_u k.castSucc)
  have eqU (x : E) (hx : x ∈ Ω) : pivot F x *ᵥ u x = pivotSource X a H x := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hinv x hx)),
      Matrix.one_mulVec]
  have eqC (x : E) (hx : x ∈ Ω) : remaining F x *ᵥ u x = restSource X a H x := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hc x hx]
  have tangent (x : E) (hx : x ∈ Ω) (i : Fin 4) : ⟪directional F i x, V x⟫_ℝ = X i x := by
    have e := congrFun (eqU x hx) (i.castAdd 6)
    simpa only [Matrix.mulVec, pivot, pivotSource, Fin.append_left, row_action, zero_mul, add_zero, V]
      using e
  have rows (x : E) (hx : x ∈ Ω) (i j : Fin 4) (hij : i ≤ j) :
      secondRow F x i j ⬝ᵥ u x = secondSource X a H x i j := by
    have cover : ∀ i j : Fin 4, i ≤ j →
        (∃ k : Fin 6, sliceI k = i ∧ sliceJ k = j) ∨ j = 3 := by decide
    rcases cover i j hij with ⟨k,rfl,rfl⟩ | rfl
    · simpa only [Matrix.mulVec, pivot, pivotSource, Fin.append_right] using
        congrFun (eqU x hx) (Fin.natAdd 4 k)
    · exact congrFun (eqC x hx) i
  refine ⟨smooth_V, (contDiffOn_const.mul ha).mul (smooth_u _),
    tangent, ?_⟩
  intro x hx i j hij
  have di {f : E → W} (hs : ContDiffOn ℝ ord f Ω) := (hs.contDiffAt (op.mem_nhds hx)).differentiableAt
    (by simp [ord])
  have et (i : Fin 4) : X i =ᶠ[𝓝 x] fun y => ⟪directional F i y, V y⟫_ℝ :=
    Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => (tangent y hy i).symm)
  apply PivotReconstruction.recover_metric V (directional F i) (directional F j) (X i) (X j)
    x (axis i) (axis j) (a x) (β x) (H x i j) (ap x hx) (di smooth_V)
    (di (smooth_partial op hf i)) (di (smooth_partial op hf j)) (et i) (et j) (mixed op hf hx i j)
  simpa only [secondRow, row_action, secondSource, V, β, directional] using rows x hx i j hij

/-- On the same open set, every smooth solution of the explicit four compatibility
equations yields smooth velocities solving the linearized conformal metric equation. -/
theorem reconstruct_on {Ω : Set E} (op : IsOpen Ω) {F : E → W} {X : Fin 4 → E → ℝ}
    {a : E → ℝ} {H : Tensor} (hf : ContDiffOn ℝ ord F Ω)
    (hX : ∀ i, ContDiffOn ℝ ord (X i) Ω) (ha : ContDiffOn ℝ ord a Ω)
    (ap : ∀ x ∈ Ω, a x ≠ 0) (hH : ∀ i j, ContDiffOn ℝ ord (fun x => H x i j) Ω)
    (hinv : ∀ x ∈ Ω, (pivot F x).det ≠ 0) (hc : compatible F X a H Ω) :
    ∃ (V : E → W) (b : E → ℝ), ContDiffOn ℝ ord V Ω ∧ ContDiffOn ℝ ord b Ω ∧
      (∀ x ∈ Ω, ∀ i, ⟪directional F i x, V x⟫_ℝ = X i x) ∧
      ∀ x ∈ Ω, ∀ i j : Fin 4, i ≤ j →
        b x * ⟪directional F i x, directional F j x⟫_ℝ +
        a x * (⟪directional F i x, directional V j x⟫_ℝ + ⟪directional F j x, directional V i x⟫_ℝ) =
          H x i j :=
  ⟨fieldVelocity F X a H,scaleVelocity F X a H,reconstruct_explicit op hf hX ha ap hH hinv hc⟩

/-- Every covector annihilating the actual fourteen rows is uniquely parametrized
by its four remaining coordinates. Thus the rows of (-C U⁻¹ | I) form a left-kernel frame. -/
theorem left_kernel_iff (F : E → W) (x : E) (hu : (pivot F x).det ≠ 0)
    (p : Fin 10 → ℝ) (q : Fin 4 → ℝ) :
    p ᵥ* pivot F x + q ᵥ* remaining F x = 0 ↔
      p = -(q ᵥ* (remaining F x * (pivot F x)⁻¹)) := by
  have h := isUnit_iff_ne_zero.mpr hu
  constructor
  · intro hz
    have eq := congrArg (fun w => w ᵥ* (pivot F x)⁻¹) (eq_neg_of_add_eq_zero_left hz)
    simpa only [Matrix.vecMul_vecMul, Matrix.neg_vecMul, Matrix.mul_nonsing_inv _ h,
      Matrix.vecMul_one] using eq
  · rintro rfl
    rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ h, Matrix.mul_one, neg_add_cancel]

/-- The actual conformal metric along an affine one-parameter family has the
geometric first variation used by reconstruction. -/
theorem metric_path_derivative (F V : E → W) (a b : E → ℝ) (x : E) (i j : Fin 4)
    (hF : DifferentiableAt ℝ F x) (hV : DifferentiableAt ℝ V x) :
    HasDerivAt (fun t : ℝ => (a x + t * b x) *
      ⟪directional (fun y => F y + t • V y) i x,
        directional (fun y => F y + t • V y) j x⟫_ℝ)
      (b x * ⟪directional F i x, directional F j x⟫_ℝ +
       a x * (⟪directional F i x, directional V j x⟫_ℝ +
         ⟪directional F j x, directional V i x⟫_ℝ)) 0 := by
  have spatial (t : ℝ) (k : Fin 4) :
      directional (fun y => F y + t • V y) k x = directional F k x + t • directional V k x := by
    simp only [directional, fderiv_add hF (hV.const_smul t), fderiv_const_smul hV,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  simp_rw [spatial]
  have dv (k : Fin 4) : HasDerivAt (fun t : ℝ => directional F k x + t • directional V k x)
      (directional V k x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (directional F k x)).add ((hasDerivAt_id (0 : ℝ)).smul_const (directional V k x))
  have da : HasDerivAt (fun t : ℝ => a x + t * b x) (b x) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (a x)).add ((hasDerivAt_id (0 : ℝ)).mul_const (b x))
  simpa [real_inner_comm (directional V i x) (directional F j x)] using da.mul ((dv i).inner ℝ (dv j))

/-- A smooth compatible field supplies an exact right inverse along affine variations
of the original conformal metric, on the original open set. -/
theorem exact_metric_derivative_on {Ω : Set E} (op : IsOpen Ω) {F : E → W} {X : Fin 4 → E → ℝ}
    {a : E → ℝ} {H : Tensor} (hf : ContDiffOn ℝ ord F Ω)
    (hX : ∀ i, ContDiffOn ℝ ord (X i) Ω) (ha : ContDiffOn ℝ ord a Ω)
    (ap : ∀ x ∈ Ω, a x ≠ 0) (hH : ∀ i j, ContDiffOn ℝ ord (fun x => H x i j) Ω)
    (hinv : ∀ x ∈ Ω, (pivot F x).det ≠ 0) (hc : compatible F X a H Ω) :
    ∃ (V : E → W) (b : E → ℝ), ContDiffOn ℝ ord V Ω ∧ ContDiffOn ℝ ord b Ω ∧
      ∀ x ∈ Ω, ∀ i j : Fin 4, i ≤ j →
        HasDerivAt (fun t : ℝ => (a x + t*b x) *
          ⟪directional (fun y => F y + t • V y) i x,
           directional (fun y => F y + t • V y) j x⟫_ℝ) (H x i j) 0 := by
  obtain ⟨V,b,hv,hb,_,eqn⟩ := reconstruct_on op hf hX ha ap hH hinv hc
  refine ⟨V,b,hv,hb,fun x hx i j hij => ?_⟩
  rw [← eqn x hx i j hij]
  exact metric_path_derivative F V a b x i j
    ((hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp [ord]))
    ((hv.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp [ord]))

/-- Smoothness of the actual elimination coefficients throughout the nondegenerate chart. -/
theorem elimination_smooth {Ω : Set E} (op : IsOpen Ω) {F : E → W}
    (hf : ContDiffOn ℝ ord F Ω) (hinv : ∀ x ∈ Ω, (pivot F x).det ≠ 0)
    (i : Fin 4) (k : Fin 10) : ContDiffOn ℝ ord
      (fun x => (remaining F x * (pivot F x)⁻¹) i k) Ω := by
  change ContDiffOn ℝ ord (fun x => ∑ j, remaining F x i j * (pivot F x)⁻¹ j k) Ω
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.mul _ (PivotRegularity.inverse_entry_on _ (pivot_smooth op hf) hinv j k)
  exact row_smooth (smooth_partial op (smooth_partial op hf i) 3)
    ((smooth_partial op hf i).inner ℝ (smooth_partial op hf 3)) j

end
end Schlafli.FourDimReconstruction

