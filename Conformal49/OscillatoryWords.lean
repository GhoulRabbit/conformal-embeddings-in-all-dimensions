import Conformal49.HamiltonFamily
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differential words in the four physical variables with time and frequency parameters. -/
namespace Conformal49.OscillatoryWords
open Matrix Set Filter Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily
open scoped Topology ContDiff
noncomputable section

def spatial : E →L[ℝ] TimePhase :=
  (ContinuousLinearMap.inr ℝ ℝ ReferenceRays.PhaseSpace).comp (ContinuousLinearMap.inl ℝ E E)

def covector (S : TimePhase → ℝ) (z : TimePhase) : X :=
  fun i => fderiv ℝ S z (spatial (unitVector i))

def covectorMap (a : X) : X →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

theorem covectorMap_apply (a v : X) : covectorMap a v = a ⬝ᵥ v := by
  simp [covectorMap,ContinuousLinearMap.sum_apply,dotProduct]

theorem spatial_derivative (S : TimePhase → ℝ) (z : TimePhase) (v : X) :
    fderiv ℝ S z (spatial v) = covector S z ⬝ᵥ v := by
  have dec : spatial v = ∑ i, v i • spatial (unitVector i) := by
    have eqn : v = ∑ i, v i • unitVector i := by
      ext j; simp [Finset.sum_apply,Pi.smul_apply,unitVector,smul_eq_mul]
    have lifted := congrArg spatial eqn
    simpa only [map_sum,map_smul] using lifted
  rw [dec,map_sum]
  simp only [map_smul,smul_eq_mul,covector,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem covector_smooth {U : Set TimePhase} (op : IsOpen U) {S : TimePhase → ℝ}
    (sm : ContDiffOn ℝ ord S U) : ContDiffOn ℝ ord (covector S) U :=
  contDiffOn_pi.mpr fun i => DirectionalJetWords.dir_smooth op sm (spatial (unitVector i))

structure Op where
  vector : TimePhase → E
  scalar : TimePhase → ℝ

def Op.SmoothOn (p : Op) (U : Set TimePhase) : Prop :=
  ContDiffOn ℝ ord p.vector U ∧ ContDiffOn ℝ ord p.scalar U

def Op.apply (p : Op) (u : TimePhase → ℝ) (z : TimePhase) : ℝ :=
  p.scalar z * u z + fderiv ℝ u z (spatial (p.vector z))

def Op.symbol (p : Op) (z : TimePhase) (ξ : X) := p.vector z ⬝ᵥ ξ

def Op.frequency (p : Op) (S : TimePhase → ℝ) (z : TimePhase) := p.symbol z (covector S z)

theorem Op.frequency_smooth {p : Op} {U : Set TimePhase} (op : IsOpen U) (hp : p.SmoothOn U)
    {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U) : ContDiffOn ℝ ord (p.frequency S) U :=
  RayVariation.dot_smooth hp.1 (covector_smooth op hs)

theorem Op.apply_smooth {p : Op} {U : Set TimePhase} (op : IsOpen U) (hp : p.SmoothOn U)
    {u : TimePhase → ℝ} (hu : ContDiffOn ℝ ord u U) : ContDiffOn ℝ ord (p.apply u) U :=
  (hp.2.mul hu).add ((hu.fderiv_of_isOpen op (m := ord) (by simp [ord])).clm_apply (spatial.contDiff.comp_contDiffOn hp.1))

theorem Op.product (p : Op) {u v : TimePhase → ℝ} {z : TimePhase}
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) :
    p.apply (fun y => u y * v y) z = p.apply u z * v z + u z * fderiv ℝ v z (spatial (p.vector z)) := by
  unfold Op.apply
  rw [fderiv_mul du dv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

def symbol : List Op → TimePhase → X → ℝ
  | [], _, _ => 1
  | p :: w, z, ξ => p.symbol z ξ * symbol w z ξ

def velocity : List Op → TimePhase → X → X
  | [], _, _ => 0
  | p :: w, z, ξ => (symbol w z ξ) • p.vector z + (p.symbol z ξ) • velocity w z ξ

theorem symbol_derivative (w : List Op) (z : TimePhase) (ξ : X) :
    HasFDerivAt (symbol w z) (covectorMap (velocity w z ξ)) ξ := by
  induction w with
  | nil =>
    have h : covectorMap (0 : X) = 0 := by ext v; simp [covectorMap_apply]
    simpa only [symbol,velocity,h] using (hasFDerivAt_const (1:ℝ) ξ)
  | cons p w ih =>
    have hp : HasFDerivAt (p.symbol z) (covectorMap (p.vector z)) ξ := by
      apply (covectorMap (p.vector z)).hasFDerivAt.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun x => (covectorMap_apply _ _).symm
    apply (hp.mul ih).congr_fderiv
    ext v
    simp only [velocity,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      covectorMap_apply,add_dotProduct,smul_dotProduct]
    ring

def principal (w : List Op) (S : TimePhase → ℝ) (z : TimePhase) := symbol w z (covector S z)

theorem principal_smooth {U : Set TimePhase} (op : IsOpen U) (w : List Op)
    (hw : ∀ p ∈ w, Op.SmoothOn p U) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U) :
    ContDiffOn ℝ ord (principal w S) U := by
  induction w with
  | nil => exact contDiffOn_const
  | cons p w ih =>
    exact (Op.frequency_smooth op (hw _ (List.mem_cons_self ..)) hs).mul
      (ih (fun q h => hw q (List.mem_cons_of_mem _ h)))

/-- Coefficient one degree below the principal power when differentiating an oscillation. -/
def transport : List Op → (TimePhase → ℝ) → (TimePhase → ℝ) → TimePhase → ℝ
  | [], _, _, _ => 0
  | p :: w, S, u, z => p.apply (fun y => principal w S y * u y) z +
      p.frequency S z * transport w S u z

theorem transport_formula {U : Set TimePhase} (op : IsOpen U) (w : List Op)
    (hw : ∀ p ∈ w, Op.SmoothOn p U) {S u : TimePhase → ℝ}
    (hs : ContDiffOn ℝ ord S U) (hu : ContDiffOn ℝ ord u U) {z : TimePhase} (hz : z ∈ U) :
    transport w S u z = transport w S (fun _ => 1) z * u z +
      fderiv ℝ u z (spatial (velocity w z (covector S z))) := by
  induction w with
  | nil => simp [transport,velocity]
  | cons p w ih =>
    have sw : ∀ q ∈ w, Op.SmoothOn q U := fun q h => hw q (List.mem_cons_of_mem _ h)
    have reg := ((principal_smooth op w sw hs).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp [ord])
    have d := (hu.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp [ord])
    simp only [transport,velocity,mul_one]
    rw [Op.product p reg d,ih sw,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    change (p.apply (principal w S) z * u z + principal w S z * _) +
      p.frequency S z * _ = _ + (principal w S z * _ + p.frequency S z * _)
    ring

end
end Conformal49.OscillatoryWords
