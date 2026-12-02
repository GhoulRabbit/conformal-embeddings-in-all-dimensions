import Schlafli.ActualTorusStability
import Schlafli.GeometricFourierPencil
import Schlafli.PhysicalGeneratorBridgeSymbol
import Schlafli.EllipticDirectionControl
import Schlafli.GeometricLatticeBounds
import Schlafli.GeometricPrincipalCancellation

namespace Schlafli.GeometricFourierControl
open Set MeasureTheory ThreeMovingGeometry ThreeMovingPencil PhysicalGalerkin
open TorusEvolutionEnergy FourierCoupling FrequencyGain FourierSchur
open PhysicalGeneratorBridge PhysicalGeneratorBridgeSymbol
noncomputable section

def planeEntry (B : Block) (i j : Comps) : ℝ → ℝ → ℂ :=
  plane (fun y => entries B y i j)

def EntryFour (B : Block) (C : ℝ) := ∀ i j, PeriodicFour (planeEntry B i j) C

/-- Complex physical block associated with a real matrix on the product circle. -/
def realBlock (D : PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (hc : ∀ i j, Continuous (fun y => D y i j)) : Block := fun i j =>
  ⟨fun x => (D (PhysicalCoefficientBridge.spaceEquiv x) i j : ℝ),
    Complex.continuous_ofReal.comp ((hc i j).comp (Homeomorph.finTwoArrow (X:=UnitAddCircle)).continuous)⟩

theorem field_realBlock (D : PrincipalBridge.Torus → ThreePolynomialEnergy.Mat) (hc) :
    (fun y => SpatialAdjoint.operator (D y)) = field (realBlock D hc) := by
  funext y
  change assemble (fun i j => ((D y i j : ℝ):ℂ)) = assemble _
  congr 1

theorem block_continuous (B : Block) : Continuous (field B) := by
  apply assemble.continuous.comp
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  exact (B i j).continuous.comp (Homeomorph.finTwoArrow (X:=UnitAddCircle)).symm.continuous

theorem entry_decay (B : Block) (C : ℝ) (h : EntryFour B C) (d : Freq) (i j : Comps) :
    ‖coeff (mode d) (B i j)‖ ≤ C*latticeWeight 4 d := by
  have c : Continuous (fun y => entries B y i j) :=
    (B i j).continuous.comp (Homeomorph.finTwoArrow (X:=UnitAddCircle)).symm.continuous
  have he := @haar_square (fun y => entries B y i j) c d
  rw [PhysicalCoefficientBridge.scalar_coefficient]
  change ‖∫ y, PrincipalBridge.wave (-d) y * entries B y i j ∂PrincipalBridge.haar‖ ≤ _
  rw [he]
  have p := h i j
  simpa [planeEntry,latticeWeight,Int.cast_natAbs,Nat.cast_max,div_eq_mul_inv] using
    TorusCoefficientDecay.periodic_field_decay p.reg p.px p.py p.val p.dx p.dy d.1 d.2

theorem block_decay (B : Block) {C : ℝ} (hC : 0 ≤ C) (h : EntryFour B C) (d : Freq) :
    ‖matrixCoeff B d‖ ≤ (‖assemble‖*C)*latticeWeight 4 d := by
  let x : Entries := fun i j => coeff (mode d) (B i j)
  have hr : 0 ≤ C*latticeWeight 4 d := mul_nonneg hC (latticeWeight_nonneg _ _)
  have hx : ‖x‖ ≤ C*latticeWeight 4 d :=
    (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hr).mpr fun j => entry_decay B C h d i j
  change ‖assemble x‖ ≤ _
  exact (assemble.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm)

def principalSize (C : ℝ) := (2*Real.pi)*(‖assemble‖*C)

theorem principal_decay (A : Fin 2 → Block) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, EntryFour (A j) C) (j : Fin 2) (d : Freq) :
    ‖principalCoeff A (j,d)‖ ≤ principalSize C * latticeWeight 4 d := by
  have scale : ‖principalCoeff A (j,d)‖ = (2*Real.pi)*‖matrixCoeff (A j) d‖ := by
    calc
      _ = ‖((2*Real.pi : ℝ):ℂ)‖ * ‖matrixCoeff (A j) d‖ :=
        norm_smul (((2*Real.pi : ℝ):ℂ)) (matrixCoeff (A j) d)
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [scale]
  exact (mul_le_mul_of_nonneg_left (block_decay _ hC (h j) d) (show 0 ≤ 2*Real.pi by positivity)).trans_eq
    (mul_assoc _ _ _).symm

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

def refOp (z : Jet) (d : Direction) :=
  SpatialAdjoint.operator (SpatialAdjoint.gram (normalized z d))

def liftedEnergy (R : Op Hilbert) (basis : ι → Op Hilbert)
    (F : ι → Direction → ℝ → ℝ → ℂ) (d : Direction) {C : ι → ℝ}
    (hF : ∀ i, PeriodicFour (F i d) (C i)) :=
  energyField R basis (fun i => descend (F i d) (hF i).px (hF i).py)

theorem lifted_continuous (R : Op Hilbert) (basis : ι → Op Hilbert)
    (F : ι → Direction → ℝ → ℝ → ℂ) (d : Direction) {C : ι → ℝ}
    (hF : ∀ i, PeriodicFour (F i d) (C i)) :
    Continuous (liftedEnergy R basis F d hF) := by
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  exact (descend_continuous _ _ _ (hF i).reg.continuous).smul continuous_const

theorem full_symbol (z : Jet) (w : Freq → Transverse) (basis : ι → Op Hilbert)
    (F : ι → Direction → ℝ → ℝ → ℂ) (U : τ → Op Hilbert) (g : τ → Direction → ℝ → ℝ → ℂ)
    {CF : ι → ℝ} {CG : τ → ℝ} (hF : ∀ i k, PeriodicFour (F i (w k)) (CF i))
    (hg : ∀ i k, PeriodicFour (g i (w k)) (CG i))
    (rep : ∀ k, liftedEnergy (refOp z (w k)) basis F (w k) (fun i => hF i k) =
      liftedEnergy 0 U g (w k) (fun i => hg i k)) :
    ActualTorusStability.symbol z w basis F =
      fun d k => symbolCoeff U g d (w k) := by
  funext d k
  calc
    _ = PrincipalBridge.coeff (liftedEnergy (refOp z (w k)) basis F (w k) (fun i => hF i k)) d :=
      (periodic_energy_coeff _ _ _ _ CF (fun i => hF i k) d).symm
    _ = PrincipalBridge.coeff (liftedEnergy 0 U g (w k) (fun i => hg i k)) d := congrArg (fun f => PrincipalBridge.coeff f d) (rep k)
    _ = _ := by simpa only [ite_self,zero_add] using
        periodic_energy_coeff (0 : Op Hilbert) U g (w k) CG (fun i => hg i k) d

def w (k : Freq) := GeometricFourierPencil.direction (CutoffCommutator.coord k)

theorem pointwise_ext {V : Type*} {f g : PrincipalBridge.Torus → V}
    (h : ∀ (x y : ℝ), f (x,y) = g (x,y)) : f = g := by
  funext q
  obtain ⟨x,y⟩ := q
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact h x y

theorem energy_coefficient (z : Jet) (basis : ι → Op Hilbert)
    (F : ι → Direction → ℝ → ℝ → ℂ) {CF : ι → ℝ}
    (hF : ∀ i k, PeriodicFour (F i (w k)) (CF i))
    (D : Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (rep : ∀ k (x y : ℝ), GeometricFourierPencil.energyField D k (x,y) =
      refOp z (w k) + ∑ i, F i (w k) x y • basis i) :
    (∀ k, Continuous (GeometricFourierPencil.energyField D k)) ∧
      (fun d k => PrincipalBridge.coeff (GeometricFourierPencil.energyField D k) d) =
        ActualTorusStability.symbol z w basis F := by
  have eq (k : Freq) : GeometricFourierPencil.energyField D k =
      liftedEnergy (refOp z (w k)) basis F (w k) (fun i => hF i k) :=
    pointwise_ext (rep k)
  constructor
  · intro k; rw [eq]; apply lifted_continuous
  · funext d k
    rw [eq k]
    exact periodic_energy_coeff _ _ _ _ CF (fun i => hF i k) d

private theorem full_eq (z : Jet) (basis : ι → Op Hilbert) (F : ι → Direction → ℝ → ℝ → ℂ)
    (U : τ → Op Hilbert) (g : τ → Direction → ℝ → ℝ → ℂ)
    {CF : ι → ℝ} {CG : τ → ℝ} (hF : ∀ i k, PeriodicFour (F i (w k)) (CF i))
    (hg : ∀ i d, d ∈ directions → PeriodicFour (g i d) (CG i))
    (rep : ∀ k (x y : ℝ), refOp z (w k) + ∑ i, F i (w k) x y • basis i =
      ∑ i, g i (w k) x y • U i) :
    ActualTorusStability.symbol z w basis F =
      fun d k => symbolCoeff U g d (w k) := by
  apply full_symbol z w basis F U g hF (fun i k => hg i _ (GeometricFourierPencil.unit_direction _))
  intro k
  apply pointwise_ext
  intro x y
  change refOp z (w k) + _ = 0 + _
  rw [zero_add]
  exact rep k x y

/-- Build all the Fourier estimates used in the physical Galerkin theorem from uniform
physical-space bounds. The two reconstruction equalities are pointwise identities of
finite matrices on the plane. The second compares the whole energy in a fixed basis
at different directions; the first identifies the physical Gram energy of the pencil. -/
def of_physical (I : Set ℝ) (z : Jet) (basis : ι → Op Hilbert)
    (F : ℝ → ι → Direction → ℝ → ℝ → ℂ) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    (D : ℝ → Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (hA : ∀ t ∈ I, ∀ j, GeometricFourierPencil.coefficientField (D t) j = field (A t j))
    (CA CB : ℝ) (ha : 0 ≤ CA) (hb : 0 ≤ CB)
    (aReg : ∀ t ∈ I, ∀ j, EntryFour (A t j) CA) (bReg : ∀ t ∈ I, EntryFour (B t) CB)
    (CF : ι → ℝ) (fReg : ∀ t ∈ I, ∀ i k, PeriodicFour (F t i (w k)) (CF i))
    (U : τ → Op Hilbert) (g : ℝ → τ → Direction → ℝ → ℝ → ℂ)
    (C L : τ → ℝ) (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (reg : ∀ t ∈ I, ∀ i d, d ∈ directions → PeriodicFour (g t i d) (C i))
    (diff : ∀ t ∈ I, ∀ i d e, d ∈ directions → e ∈ directions →
      PeriodicFour (fun x y => g t i d x y-g t i e x y) (L i*‖d-e‖))
    (gram : ∀ t ∈ I, ∀ k (x y : ℝ), GeometricFourierPencil.energyField (D t) k (x,y) =
      refOp z (w k) + ∑ i, F t i (w k) x y • basis i)
    (repr : ∀ t ∈ I, ∀ k (x y : ℝ), refOp z (w k) + ∑ i, F t i (w k) x y • basis i =
      ∑ i, g t i (w k) x y • U i) :
    ActualTorusStability.FourierControl I z w basis F A B := by
  let c := ∑ i, C i * ‖U i‖
  let l := ∑ i, (4*L i) * ‖U i‖
  let v := envelope c l
  let a := principalSize CA
  let b := ‖assemble‖*CB
  let r := ∑' d, latticeWeight 3 d
  have c0 : 0 ≤ c := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (norm_nonneg _)
  have l0 : 0 ≤ l := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hl i)) (norm_nonneg _)
  have a0 : 0 ≤ a := mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (mul_nonneg (norm_nonneg assemble) ha)
  have b0 : 0 ≤ b := mul_nonneg (norm_nonneg assemble) hb
  have r0 : 0 ≤ r := tsum_nonneg (latticeWeight_nonneg _)
  have v0 : 0 ≤ ∑' d, v d :=
    tsum_nonneg fun d => mul_nonneg (mul_nonneg (by norm_num) (add_nonneg c0 l0)) (latticeWeight_nonneg _ d)
  have sym (t : ℝ) (ht : t ∈ I) :=
    full_eq z basis (F t) U (g t) (fReg t ht) (reg t ht) (repr t ht)
  have en (t : ℝ) (ht : t ∈ I) :=
    EllipticDirectionControl.from_elliptic_fields U (g t) C L hc hl (reg t ht) (diff t ht)
  have ad (t : ℝ) (ht : t ∈ I) := principal_decay (A t) ha (aReg t ht)
  refine { v := fun _ => v, cH := c, cA := 2*a, cB := b, cMass := (8*a*r)*(∑' d, v d)
           posH := c0, posA := mul_nonneg (by norm_num) a0, posB := b0,
           posMass := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) a0) r0) v0
           symbolBound := ?_, symbolSum := ?_, coeffSum := ?_, masses := ?_,
           cancellation := ?_, decayH := ?_, decayA := ?_, decayB := ?_ }
  · intro t ht
    rw [sym t ht]
    exact (en t ht).1
  · intro t ht; exact (en t ht).2
  · intro t ht; exact GeometricLatticeBounds.coefficient_mass _ a0 (ad t ht)
  · intro t ht; exact mul_le_mul_of_nonneg_right (GeometricLatticeBounds.massA_tsum_le _ a0 (ad t ht)) v0
  · intro t ht m k
    have h := energy_coefficient z basis (F t) (fReg t ht) (D t) (gram t ht)
    rw [← h.2]
    exact GeometricPrincipalCancellation.cancel_scaled (D t) (A t) (hA t ht) h.1
      (fun j d => block_decay _ ha (aReg t ht j) d) m k
  · intro t ht d k
    rw [sym t ht]
    exact symbolCoeff_decay U (g t) C d (w k) (fun i => reg t ht i _ (GeometricFourierPencil.unit_direction _))
  · intro t ht; exact GeometricLatticeBounds.P_le _ a0 (ad t ht)
  · intro t ht; exact block_decay (B t) hb (bReg t ht)

abbrev Index := Comps × Comps

def unitMatrix (p : Index) : Entries := fun i j => if (i,j)=p then 1 else 0
def unitOp (p : Index) : Op Hilbert := assemble (unitMatrix p)

theorem matrix_units (M : Entries) : (∑ p : Index, M p.1 p.2 • unitOp p) = assemble M := by
  change (∑ p : Index, M p.1 p.2 • assemble (unitMatrix p)) = _
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext i j
  simp [Finset.sum_apply,unitMatrix,smul_eq_mul]

def gramEntry (D : Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (p : Index) (d : Direction) (x y : ℝ) : ℂ :=
  (SpatialAdjoint.gram (GeometricFourierPencil.combined (fun j => D j (x,y)) d) p.1 p.2 : ℝ)

theorem gram_units (D : Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (k : Freq) (x y : ℝ) :
    ∑ p, gramEntry D p (w k) x y • unitOp p = GeometricFourierPencil.energyField D k (x,y) := by
  let M := SpatialAdjoint.gram (GeometricFourierPencil.combined (fun j => D j (x,y)) (w k))
  exact matrix_units (fun i j => (M i j : ℂ))

/-- With the nine canonical matrix units the full symbol is fixed by the actual pencil.
Only the real-space identity of the specified reference plus perturbation with its Gram
matrix is supplied. All decay, summability, cancellation and direction estimates are proved. -/
def of_matrices (I : Set ℝ) (z : Jet) (basis : ι → Op Hilbert)
    (F : ℝ → ι → Direction → ℝ → ℝ → ℂ) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    (D : ℝ → Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (hA : ∀ t ∈ I, ∀ j, GeometricFourierPencil.coefficientField (D t) j = field (A t j))
    (CA CB : ℝ) (ha : 0 ≤ CA) (hb : 0 ≤ CB)
    (aReg : ∀ t ∈ I, ∀ j, EntryFour (A t j) CA) (bReg : ∀ t ∈ I, EntryFour (B t) CB)
    (CF : ι → ℝ) (fReg : ∀ t ∈ I, ∀ i k, PeriodicFour (F t i (w k)) (CF i))
    (C L : Index → ℝ) (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (reg : ∀ t ∈ I, ∀ i d, d ∈ directions → PeriodicFour (gramEntry (D t) i d) (C i))
    (diff : ∀ t ∈ I, ∀ i d e, d ∈ directions → e ∈ directions →
      PeriodicFour (fun x y => gramEntry (D t) i d x y-gramEntry (D t) i e x y) (L i*‖d-e‖))
    (gram : ∀ t ∈ I, ∀ k (x y : ℝ), GeometricFourierPencil.energyField (D t) k (x,y) =
      refOp z (w k) + ∑ i, F t i (w k) x y • basis i) :
    ActualTorusStability.FourierControl I z w basis F A B :=
  of_physical I z basis F A B D hA CA CB ha hb aReg bReg CF fReg unitOp
    (fun t => gramEntry (D t)) C L hc hl reg diff gram (fun t ht k x y =>
      (gram t ht k x y).symm.trans (gram_units (D t) k x y).symm)

def refEntry (z : Jet) (p : Index) (d : Direction) : ℂ :=
  (SpatialAdjoint.gram (normalized z d) p.1 p.2 : ℝ)

def perturb (D : Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (z : Jet) (p : Index) (d : Direction) (x y : ℝ) :=
  gramEntry D p d x y-refEntry z p d

theorem perturb_identity (D : Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (z : Jet) (k : Freq) (x y : ℝ) :
    GeometricFourierPencil.energyField D k (x,y) =
      refOp z (w k) + ∑ i, perturb D z i (w k) x y • unitOp i := by
  have ref : (∑ p, refEntry z p (w k) • unitOp p) = refOp z (w k) :=
    matrix_units (fun i j => ((SpatialAdjoint.gram (normalized z (w k)) i j : ℝ) : ℂ))
  simp only [perturb,sub_smul,Finset.sum_sub_distrib,ref,gram_units]
  abel

/-- Canonical perturbation of the reference Gram matrix. The only matching data is the
choice of the real pencil underlying the complex physical operator. -/
def of_reference (I : Set ℝ) (z : Jet) (A : ℝ → Fin 2 → Block) (B : ℝ → Block)
    (D : ℝ → Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (hA : ∀ t ∈ I, ∀ j, GeometricFourierPencil.coefficientField (D t) j = field (A t j))
    (CA CB : ℝ) (ha : 0 ≤ CA) (hb : 0 ≤ CB)
    (aReg : ∀ t ∈ I, ∀ j, EntryFour (A t j) CA) (bReg : ∀ t ∈ I, EntryFour (B t) CB)
    (CF C L : Index → ℝ) (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (fReg : ∀ t ∈ I, ∀ i k, PeriodicFour (perturb (D t) z i (w k)) (CF i))
    (reg : ∀ t ∈ I, ∀ i d, d ∈ directions → PeriodicFour (gramEntry (D t) i d) (C i))
    (diff : ∀ t ∈ I, ∀ i d e, d ∈ directions → e ∈ directions →
      PeriodicFour (fun x y => gramEntry (D t) i d x y-gramEntry (D t) i e x y) (L i*‖d-e‖)) :
    ActualTorusStability.FourierControl I z w unitOp (fun t => perturb (D t) z) A B :=
  of_matrices I z unitOp (fun t => perturb (D t) z) A B D hA CA CB ha hb aReg bReg
    CF fReg C L hc hl reg diff (fun t _ => perturb_identity (D t) z)

#print axioms of_reference
#print axioms of_matrices
#print axioms of_physical
#print axioms energy_coefficient
#print axioms entry_decay
#print axioms full_symbol
end
end Schlafli.GeometricFourierControl
